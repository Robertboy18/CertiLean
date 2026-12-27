/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Claim.ImageCall
public import CertiLean.Tactic.Certify.Call.Route
public import CertiLean.Tactic.Certify.Total.NatParam

/-!
# `f.certified.total` on an input image

The callee and module routes of `certilean` (`Tactic.Certify.Verdict`) state
`f.certified.total` for a function `f` with one `Option UInt32` parameter, whose other parameters are
`Bool`s, unsigned integers, enumerations or natural numbers and whose result is such a scalar
(`imageSignature?`), on the input image of the arguments (`Source.Claim.imageInputs`): the
`Option UInt32` as `lean_box(0)` for `none` or a pointer to a constructor block with the field
`lean_box(n)` for `some n`, built in the caller's memory (`Concrete.Runtime.objectImage`), a `Nat`
below `2 ^ 63` as `lean_box(n)`, a scalar as its word. The Lean value of the object is read back
from the source state of the image (`Concrete.Runtime.HeapImage.source`).

* The callee route (`calleeImageTotalTheorem?`), when the Clight function makes no call
  (`Clight.Statement.callFree`) or calls the header-table functions linked to it
  (`f.certified.links`): Lean source → C correctness in every runtime interface `runtime`, by
  `Closing.Input.CalleeEntryReady.totalCorrect_of_images` at `runtime`, with the body validation,
  the closure of the Clight function under its calls and the hfunction premise of
  `calleeNatTotalTheorem?`.
* The module route (`moduleImageTotalTheorem?`), for a function without `Nat` parameters, from
  the refinement `ModuleCallRefines` of the module of `f`, whose C functions are closed under
  calls into themselves: Lean source → C correctness in the runtime interface `EndToEnd.dispatcher` of the
  program, or in `GeneratedRuntime base program EndToEnd.dispatcherIds` for every `base` from the
  refinement there (`moduleRefinesAtGenerated?`), by
  `Source.Claim.totalCorrect_of_closedBody_images`, with the closure, the hfunction and the
  join-point premises of `moduleTotalTheorem?`.

* The callee and line routes for an `Option` or a product result read from the final memory
  (`calleeGeneratedTotal?`): the statement of `calleeTotalTheorem?` in
  `GeneratedRuntime base program EndToEnd.dispatcherIds` for every `base` with
  `GeneratedRuntime.ExcludesOn base`, from the refinement there
  (`calleeRefinesAtGenerated?`, `Closing.Input.CalleeEntryReady.callRefines_linked_at` with the body
  validation checked again at `Concrete.Runtime.BodyProfile.generatedRuntime`), by
  `Source.Claim.totalCorrect_of_generatedRuntime_image_scalars`.
* The module route in every generated runtime (`moduleGeneratedTotal?`): the statement of
  `moduleTotalTheorem?` or `moduleImageTotalTheorem?` in
  `GeneratedRuntime base program EndToEnd.dispatcherIds` for every `base` (with
  `GeneratedRuntime.ExcludesOn base` for a result read from the final memory), from the refinement
  of the module there (`moduleRefinesAtGenerated?`, `Closing.moduleCallRefines_linked_at` with the
  body validations of the members checked again at
  `Concrete.Runtime.BodyProfile.generatedRuntime`).

In the first two, the well-formedness of the image and of its argument
(`Concrete.Runtime.objectImage_wellFormed`), the generated types
(`Concrete.Runtime.ImageValue.generatedValueType_source` for the object), the casts
(`Concrete.Runtime.HeapImage.cast_target` for the object) and the readback equation
(`Option.casesOn` on the object, then `Eq.refl` at each `Bool` or enumeration case,
`casesProve`) are elaborated per function (`ImageSignature.proofs`); the lemmas are stated once,
for every program.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.EndToEnd

/-- A parameter of a function of `calleeImageTotalTheorem?`: a `LeanScalar`, a `Nat` (as
`Fin (2 ^ 63)`) or an `Option UInt32` read from the input image. -/
inductive ImageParameter where
  /-- A `Bool`, an unsigned integer or an enumeration. -/
  | scalar (scalar : LeanScalar)
  /-- A natural number below `2 ^ 63`. -/
  | nat
  /-- An `Option UInt32`, an object of the input image. -/
  | option

/-- The parameters of a function `f` without level parameters whose parameters are `LeanScalar`s,
`Nat`s and one `Option UInt32`, and whose result is a `LeanScalar` that does not depend on them,
with the impure parameters `parameters`: their kinds, the scalar of the result and the result
type; or `none` when `f` is not such a function. -/
def imageParameters? (f : Name) (parameters : List (Param .impure)) :
    MetaM (Option (Array ImageParameter × LeanScalar × Expr)) := do
  let some info := (← getEnv).find? f | return none
  unless info.levelParams.isEmpty do return none
  forallTelescope info.type fun xs result => do
    if result.hasFVar || xs.size != parameters.length then return none
    let some resultScalar ← LeanScalar.ofType? result | return none
    let mut kinds := #[]
    for (x, parameter) in xs.zip parameters.toArray do
      let type ← whnfR (← inferType x)
      let row := ScalarRow.ofImpureType? parameter.type
      if type.isConstOf ``Nat then
        if row.isSome then return none
        kinds := kinds.push .nat
      else if type.isAppOfArity ``Option 1 && type.appArg!.isConstOf ``UInt32 then
        if row.isSome then return none
        kinds := kinds.push .option
      else
        let some scalar ← LeanScalar.ofType? type | return none
        unless row == some scalar.impureRow do return none
        kinds := kinds.push (.scalar scalar)
    unless (kinds.filter fun | .option => true | _ => false).size == 1 do return none
    return some (kinds, resultScalar, result)


/-- Why a function `f` with an `Option UInt32` parameter and the impure parameters `parameters` is
not a function of the input-image routes (`imageParameters?`), for the reason of a missing
`f.certified.total`: more than one `Option UInt32` parameter, another parameter that is not a
`LeanScalar`, a `Nat` or an `Option UInt32`, or a result type that is not a `LeanScalar` (a `Nat`
among them); `none` when `f` has no `Option UInt32` parameter, is such a function, or its impure
parameters are not one for each Lean parameter. -/
def imageDeclined? (f : Name) (parameters : List (Param .impure)) : MetaM (Option String) := do
  if (← imageParameters? f parameters).isSome then return none
  let some info := (← getEnv).find? f | return none
  forallTelescope info.type fun xs result => do
    if xs.size != parameters.length then return none
    let mut options := 0
    let mut other? : Option String := none
    for x in xs do
      let declared ← inferType x
      let type ← whnfR declared
      if type.isAppOfArity ``Option 1 && type.appArg!.isConstOf ``UInt32 then
        options := options + 1
      else if !type.isConstOf ``Nat && (← LeanScalar.ofType? type).isNone && other?.isNone then
        other? := some s!"the parameter {(← x.fvarId!.getDecl).userName} has the type \
          {← ppExpr declared}, which is not Bool, an unsigned integer type, an enumeration, Nat \
          or Option UInt32"
    if options == 0 then return none
    if options > 1 then
      return some s!"{options} parameters have the type Option UInt32 (the input-image route \
        takes one)"
    if let some other := other? then return some s!"an Option UInt32 parameter, and {other}"
    if result.hasFVar then
      return some "an Option UInt32 parameter, and the result type depends on the parameters"
    if (← LeanScalar.ofType? result).isNone then
      return some s!"an Option UInt32 parameter, and the result has the type {← ppExpr result}, \
        which is not Bool, an unsigned integer type or an enumeration (the input-image route \
        takes a scalar result)"
    return none

/-- A function of the input-image routes (`imageParameters?`) as the terms of its statement over
the right-nested tuples `a` of its parameters. -/
structure ImageSignature where
  /-- The kinds of the parameters. -/
  kinds : Array ImageParameter
  /-- The scalar of the result. -/
  result : LeanScalar
  /-- The result type. -/
  resultType : Expr
  /-- The types of the components of the tuples: a `LeanScalar` type, `Fin (2 ^ 63)` for a `Nat`
  and `Option UInt32`. -/
  types : List Expr
  /-- The type of the tuples. -/
  inputType : Expr
  /-- The index of the `Option UInt32` parameter. -/
  optionIndex : Nat
  /-- `fun a => (objectImage o).1`, the image of the `Option UInt32` component `o`. -/
  image : Expr
  /-- `fun a => [...]`, the arguments on the image (`Source.Claim.ImageArgument`): `.scalar` of a
  scalar, `.image (.tagged x.val)` of a `Nat` and `.image (objectImage o).2` of `o`. -/
  args : Expr
  /-- `fun a => f ...`, with `x.val` for a `Nat`. -/
  fn : Expr
  /-- `fun b => res b`, the scalar of the result. -/
  res : Expr
  /-- The injectivity of the Clight values of the scalars of the result. -/
  injective : Expr

/-- The representations of the parameters of `signature` in the scope of `f.certified.total`. -/
def ImageSignature.inputs (signature : ImageSignature) : List TotalRepresentation :=
  signature.kinds.toList.map fun
    | .scalar _ => .scalar
    | .nat => .taggedNat
    | .option => .optionObject

/-- The statement terms of a function `f` of the input-image routes with the impure parameters
`parameters` (`ImageSignature`), `none` when `f` is not such a function (`imageParameters?`), or
why there is none: more than 64 cases of the readback equation. -/
def imageSignature? (f : Name) (parameters : List (Param .impure)) :
    Elab.TermElabM (Except String (Option ImageSignature)) := do
  let some (kinds, result, resultType) ← imageParameters? f parameters | return .ok none
  let splits := kinds.toList.filterMap fun | .scalar scalar => scalar.cases? | _ => none
  let leaves := splits.foldl (fun n (_, constructors) => n * constructors.length) 2
  unless leaves ≤ 64 do
    return .error s!"the readback equation has {leaves} cases (more than 64)"
  let some optionIndex := kinds.findIdx? fun | .option => true | _ => false
    | return .ok none
  let natType ← Elab.Term.elabType (← `(Fin (2 ^ 63)))
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let natType ← instantiateMVars natType
  let optionType := mkApp (mkConst ``Option [0]) (mkConst ``UInt32)
  let types := kinds.toList.map fun
    | .scalar scalar => scalar.leanType
    | .nat => natType
    | .option => optionType
  let inputType ← types.dropLast.foldrM (fun t rest => mkAppM ``Prod #[t, rest]) types.getLast!
  let count := kinds.size
  let argumentType := mkConst ``Source.Claim.ImageArgument
  let objectImage (o : Expr) := mkApp (mkConst ``CompCert.V318.Concrete.Runtime.objectImage) o
  let (image, args, fn) ← withLocalDeclD `a inputType fun a => do
    let parts ← Tactic.Header.tupleComponents a count
    let imageArgument := mkApp (mkConst ``Source.Claim.ImageArgument.image)
    let arguments ← (parts.toList.zip kinds.toList).mapM fun (x, kind) => do
      match kind with
      | .scalar scalar =>
        return mkApp (mkConst ``Source.Claim.ImageArgument.scalar) (scalar.encode x)
      | .nat =>
        let payload ← mkAppM ``Fin.val #[x]
        return imageArgument
          (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.ImageValue.tagged) payload)
      | .option => return imageArgument (← mkAppM ``Prod.snd #[objectImage x])
    let values ← (parts.toList.zip kinds.toList).mapM fun (x, kind) => match kind with
      | .nat => mkAppM ``Fin.val #[x]
      | _ => pure x
    return (← mkLambdaFVars #[a] (← mkAppM ``Prod.fst #[objectImage parts[optionIndex]!]),
      ← mkLambdaFVars #[a] (← mkListLit argumentType arguments),
      ← mkLambdaFVars #[a] (mkAppN (mkConst (specName (← getEnv) f)) values.toArray))
  let res ← withLocalDeclD `b resultType fun b => mkLambdaFVars #[b] (result.encode b)
  let injective ← result.injective
  return .ok (some ⟨kinds, result, resultType, types, inputType, optionIndex, image, args, fn,
    res, injective⟩)

/--
The proofs of the premises of `Source.Claim.totalCorrect_of_closedBody_images` and
`Closing.Input.CalleeEntryReady.totalCorrect_of_images` after the image, for `signature` of `f` in
the program `programE` and the runtime interface `runtimeE`, from `wellFormedStep`, the statement
after the image: the arguments `wellFormed`, `args`, `argumentsWellFormed`, `res`, `inj`, `f`,
`typed`, `casted` and `readback`, and the conclusion. The image and the argument of the object are
well-formed (`objectImage_wellFormed`), a tagged `x.val` is below `2 ^ 63` (`Fin.isLt`); a tagged
argument and the object have an object type (`ImageValue.generatedValueType_source`), a scalar its
row; the cast of a scalar fixes it (`Calls.castedLemma`), that of a tagged word too, and that of
the object pointer (`HeapImage.cast_target`); the readback equation is proved by `Option.casesOn`
on the object and, at each `Bool` or enumeration case, by `Eq.refl` at fuel `fuel` (`reflLeaf`),
or with `normalize` by `normalizedLeaf`.
-/
def ImageSignature.proofs (signature : ImageSignature) (f : Name) (programE runtimeE : Expr)
    (fuel : Nat) (normalize : Bool) (wellFormedStep : Expr) :
    Elab.TermElabM (Except String (Array Expr × Expr)) := do
  let (kinds, types, inputType, optionIndex) :=
    (signature.kinds, signature.types, signature.inputType, signature.optionIndex)
  let (args, fn, res, injective) :=
    (signature.args, signature.fn, signature.res, signature.injective)
  let count := kinds.size
  let optionType := mkApp (mkConst ``Option [0]) (mkConst ``UInt32)
  -- wellFormed
  let .forallE _ wellFormedDomain _ _ ← whnfR wellFormedStep
    | return .error "unexpected statement"
  let wellFormedE ← moduleTotalTheorem?.elabProof
    (← `(fun _ => (CertiLean.CompCert.V318.Concrete.Runtime.objectImage_wellFormed _).1))
    (← Core.betaReduce wellFormedDomain)
  let argumentsStep ← Meta.instantiateForall (← instantiateNext wellFormedStep wellFormedE) #[args]
  -- argumentsWellFormed
  let .forallE _ argumentsDomain _ _ ← whnfR argumentsStep
    | return .error "unexpected statement"
  let mut argumentsTerm ← `(List.forall_mem_nil _)
  for kind in kinds.reverse do
    let head ← match kind with
      | .scalar _ => `(trivial)
      | .nat => `(Fin.isLt _)
      | .option => `((CertiLean.CompCert.V318.Concrete.Runtime.objectImage_wellFormed _).2)
    argumentsTerm ← `(List.forall_mem_cons.2 ⟨$head, $argumentsTerm⟩)
  let argumentsE ← moduleTotalTheorem?.elabProof (← `(fun _ => $argumentsTerm))
    (← Core.betaReduce argumentsDomain)
  let typedStep ← Meta.instantiateForall (← instantiateNext argumentsStep argumentsE)
    #[res, injective, fn]
  -- typed
  let .forallE _ typedDomain _ _ ← whnfR typedStep | return .error "unexpected statement"
  let mut typedTerm ← `(.nil)
  for kind in kinds.reverse do
    let head ← match kind with
      | .scalar _ => `(.scalar _)
      | .nat => `(.tagged _ _ rfl)
      | .option =>
        `(CertiLean.CompCert.V318.Concrete.Runtime.ImageValue.generatedValueType_source _ _ rfl)
    typedTerm ← `(.cons $head $typedTerm)
  let typedE ← moduleTotalTheorem?.elabProof (← `(fun _ => $typedTerm))
    (← Core.betaReduce typedDomain)
  let castedStep ← instantiateNext typedStep typedE
  -- casted
  let .forallE _ castedDomain _ _ ← whnfR castedStep | return .error "unexpected statement"
  let castedFns ← kinds.mapIdxM fun i kind => withLocalDeclD `a inputType fun a => do
    let parts ← Tactic.Header.tupleComponents a count
    match kind with
    | .scalar scalar =>
      some <$> mkLambdaFVars #[a] (Calls.castedLemma programE runtimeE scalar parts[i]!)
    | _ => pure none
  let (aId, memoryId, initialId) := (mkIdent `a, mkIdent `memory, mkIdent `initialMemory)
  let mut castedTerm ← `(.nil)
  for (castedFn, kind) in castedFns.reverse.zip kinds.reverse do
    let head ← match castedFn, kind with
      | some castedFn, _ => do
        let castedS ← Elab.Term.exprToSyntax castedFn
        `($castedS $aId $memoryId)
      | none, .option =>
        `(CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.cast_target _ $initialId
          $memoryId (CertiLean.CompCert.V318.Concrete.Runtime.objectImage_wellFormed _).2)
      | none, _ => `(rfl)
    castedTerm ← `(.cons $head $castedTerm)
  let castedE ← moduleTotalTheorem?.elabProof
    (← `(fun $aId $memoryId $initialId => $castedTerm)) (← Core.betaReduce castedDomain)
  let readbackStep ← instantiateNext castedStep castedE
  -- readback
  let .forallE _ readbackDomain _ _ ← whnfR readbackStep | return .error "unexpected statement"
  let .forallE _ _ readbackBody _ := readbackDomain | return .error "unexpected statement"
  let fuelE := mkNatLit fuel
  let leaf (goal : Expr) : MetaM Expr := do
    let .app (.app (.const ``Exists [level]) fuelType) body ← whnfR goal
      | throwError "not an existential: {goal}"
    let equation := (mkApp body fuelE).headBeta
    return mkApp4 (mkConst ``Exists.intro [level]) fuelType body fuelE
      (← if normalize then normalizedLeaf f equation else reflLeaf equation)
  let binders := (List.range count).zip types |>.map
    fun (i, type) => (Name.mkSimple s!"x{i}", fun _ => pure type)
  let readbackE ← withLocalDeclsD binders.toArray fun ys => do
    let goal ← Core.betaReduce (readbackBody.instantiate1 (← tupleOf ys.toList))
    let caseSplits := (ys.toList.zip kinds.toList).filterMap fun (y, kind) => match kind with
      | .scalar scalar => (scalar.cases?).map fun (casesOn, constructors) =>
        (y, casesOn, constructors)
      | _ => none
    let o := ys[optionIndex]!
    let motive ← withLocalDeclD `o optionType fun y =>
      mkLambdaFVars #[y] (goal.replaceFVar o y)
    let noneE := mkApp (mkConst ``Option.none [0]) (mkConst ``UInt32)
    let noneProof ← casesProve leaf (goal.replaceFVar o noneE) caseSplits
    let someProof ← withLocalDeclD `n (mkConst ``UInt32) fun n => do
      let someE := mkApp2 (mkConst ``Option.some [0]) (mkConst ``UInt32) n
      mkLambdaFVars #[n] (← casesProve leaf (goal.replaceFVar o someE) caseSplits)
    let proof := mkAppN (mkConst ``Option.casesOn [Level.zero, Level.zero])
      #[mkConst ``UInt32, motive, o, noneProof, someProof]
    let curried ← mkLambdaFVars ys proof
    withLocalDeclD `a inputType fun a => do
      mkLambdaFVars #[a] (mkAppN curried (← Tactic.Header.tupleComponents a count))
  let type ← Core.betaReduce (← instantiateNext readbackStep readbackE)
  return .ok (#[wellFormedE, args, argumentsE, res, injective, fn, typedE, castedE, readbackE],
    type)

/--
The statement, proof and scope (every runtime interface, scalar, tagged `Nat` and `Option UInt32`
arguments, a scalar result) of `f.certified.total` through the callee route for a function `f` with
one `Option UInt32` parameter (`imageSignature?`) and the impure parameters `parameters`, from
the refinement `refinesE` of the callee or line route of the Clight function `functionE` of the
program `programE`, whose body is call-free when `callFree` and whose linked functions have the C
names `headerSymbols`; `none` when `f` is not such a function, or else why there is none. The
statement is

`∀ runtime, TotalCorrect (clightSystem program runtime function)
  ((imageInputs program runtime image args).atCalls _)
  (clightOutputs program runtime (fun b => scalarValue (res b)) inj) (fun a => f ...)`

over the right-nested tuples `a` of the parameters (`ImageSignature`). The proof is
`Closing.Input.CalleeEntryReady.totalCorrect_of_images` at `runtime`, with the body validation and
closure of `calleeNatTotalTheorem?` and the premises after the image of `ImageSignature.proofs`
at fuel `1`.
-/
def calleeImageTotalTheorem? (f : Name) (parameters : List (Param .impure)) (callFree : Bool)
    (headerSymbols : List String) (programE functionE refinesE : Expr) (normalize : Bool := false) :
    Elab.TermElabM (Except String (Option TotalStatement)) := do
  let signature ← match ← imageSignature? f parameters with
    | .error reason => return .error reason
    | .ok none => return .ok none
    | .ok (some signature) => pure signature
  unless callFree || !headerSymbols.isEmpty do
    return .error "an Option UInt32 parameter: the Clight function makes a call and links no \
      header-table function (the route at every runtime interface takes a call-free function, \
      or one that calls linked header-table functions)"
  let unlinked : Except String (Option TotalStatement) := .error "an Option UInt32 parameter: \
    the refinement is not of the callee or line route (the route at every runtime interface \
    takes `Closing.Input.CalleeReady.callRefines` or `Closing.Input.LineCalleeReady.callRefines` \
    of a body validation, or their forms `callRefines_linked`)"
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
  let theoremE := mkConst ``Closing.Input.CalleeEntryReady.totalCorrect_of_images
  let trueEq := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let inputProgramE := mkApp (mkConst ``Closing.Input.program) inputE
  let inputFunctionE := mkApp (mkConst ``Closing.Input.function) inputE
  withLocalDeclD `runtime (mkConst ``CompCert.V318.Concrete.Runtime.Interface) fun runtime => do
    let readyHead := #[inputE, signature.inputType, signature.resultType, entryE, calleeBodyE,
      linksE, linkedE, runtime, mkConst ``EndToEnd.dispatcherIds]
    let bodyReadyStep ← Meta.instantiateForall (← inferType theoremE) readyHead
    -- bodyReady: the validation at `runtime`, over `input.linkedFunctions []` without a link
    let .forallE _ bodyReadyDomain _ _ := bodyReadyStep | return .error "unexpected statement"
    let bodyReadyE ← if linked then pure (bodyReadyAt bodyReady runtime)
      else linkedNil inputE (bodyReadyAt bodyReady runtime) bodyReadyDomain
    let closedStep ← instantiateNext bodyReadyStep bodyReadyE
    -- closed: the function alone for a call-free body, or else the definitions of the C names of
    -- the function and of the linked functions, with no external function
    let .forallE _ _ (.forallE _ _ (.forallE _ closedDomain _ _) _) _ := closedStep
      | return .error "unexpected statement"
    let stringType := mkConst ``String
    let namesE ← mkListLit stringType
      (mkApp (mkConst ``EmitC.Surface.FunctionDefinition.name)
        (mkApp (mkConst ``Closing.Input.definition) inputE) :: headerSymbols.map toExpr)
    let closedE ← if callFree then
        let modelArgs := closedDomain.getAppArgs
        unless modelArgs.size == 5 do return .error "unexpected statement"
        mkAppM ``CompCert.V318.ClightSemantics.CallsClosed.externalCallsClosed
          #[mkAppN (mkConst ``CompCert.V318.ClightSemantics.CallsClosed.of_callFree)
            #[modelArgs[0]!, modelArgs[1]!, inputFunctionE, trueEq]]
      else
        let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
          #[none, none, none, none, none, none, none, none,
            mkApp (mkConst ``Closing.Input.programCertificate) inputE]
        let noneE := Expr.lam `external (mkConst ``CompCert.V318.Clight.ExternalFunction)
          (mkConst ``False) .default
        let closedHead := mkAppN (mkConst ``Source.Claim.externalCallsClosed_of_names)
          #[inputProgramE, runtime, noneE, mkApp (mkConst ``List.nil [0]) stringType, namesE,
            namesNodupE, trueEq]
        let .forallE _ externalDomain _ _ ← whnfR (← inferType closedHead)
          | return .error "unexpected statement"
        let externalE ← moduleTotalTheorem?.elabProof
          (← `(fun _ member => (List.not_mem_nil member).elim)) externalDomain
        pure (mkApp closedHead externalE)
    let closedArgs := (← inferType closedE).getAppArgs
    unless closedArgs.size == 5 do return .error "unexpected closure"
    let hfunctionStep ← instantiateNext
      (← Meta.instantiateForall closedStep #[closedArgs[2]!, closedArgs[4]!]) closedE
    -- hfunction: the function itself, or the definition of its C name
    let .forallE _ hfunctionDomain _ _ := hfunctionStep | return .error "unexpected statement"
    let hfunctionE ← if callFree then mkEqRefl inputFunctionE
      else match ← firstNamedFunction? namesE hfunctionDomain with
        | .error reason => return .error reason
        | .ok proof => pure proof
    let head := readyHead ++ #[bodyReadyE, closedArgs[2]!, closedArgs[4]!, closedE, hfunctionE,
      trueEq, signature.image]
    let wellFormedStep ← Meta.instantiateForall (← instantiateNext hfunctionStep hfunctionE)
      #[trueEq, signature.image]
    let (tail, type) ← match ← signature.proofs f inputProgramE runtime 1 normalize
        wellFormedStep with
      | .error reason => return .error reason
      | .ok proofs => pure proofs
    -- the statement names the program and the function of the certificate
    let type := type.replace fun e =>
      if e == inputProgramE then some programE
      else if e == inputFunctionE then some functionE
      else none
    let statement ← mkForallFVars #[runtime] type
    let proof ← mkLambdaFVars #[runtime] (mkAppN theoremE (head ++ tail))
    let scope : TotalScope := { runtime := .every, inputs := signature.inputs, output := .scalar }
    return .ok (some ⟨statement, proof, scope⟩)

/--
The statement, proof and scope (`EndToEnd.dispatcher` or `GeneratedRuntime`, scalar and
`Option UInt32` arguments, a scalar result) of `f.certified.total` through the module route for a
function `f` with one `Option UInt32` parameter and no `Nat` parameter (`imageSignature?`; a `Nat`
total is stated in every runtime interface only) and the impure parameters `parameters`, from the
refinement `refinesE` of the module route (`ModuleCallRefines`, `ModuleRefinement`); `none` when
`f` is not such a function, or else why there is none. Without `generated?` the statement is that
of `calleeImageTotalTheorem?` at the runtime interface `dispatcher program`. With
`generated? = some (base, refinesAt)`, where `refinesAt` is the refinement of the module route at
`GeneratedRuntime base program dispatcherIds` (`ModuleCallRefinesAt`) for the local `base`, it is
that statement at `GeneratedRuntime base program dispatcherIds` for every `base` (the scope
`TotalRuntime.generatedRuntime`). The proof is
`Source.Claim.totalCorrect_of_closedBody_images` at that runtime interface and `dispatcherIds`, with
the C functions of the members (with the functions of `lean.h` with a header row
`headerSymbols` that the C file calls, when the members alone are not closed:
`ModuleRefinement.closedNames?`) closed under calls into themselves with no external function
(`externalCallsClosed_of_names` from `namesClosedCheck`) and lexically scoped join points
(`bodiesScopedCheck`) as in `moduleTotalTheorem?`, and the premises after the image of
`ImageSignature.proofs` at the fuel of the number of members.
-/
def moduleImageTotalTheorem? (f : Name) (parameters : List (Param .impure)) (refinesE : Expr)
    (headerSymbols : List String := []) (normalize : Bool := false)
    (generated? : Option (Expr × Expr) := none) :
    Elab.TermElabM (Except String (Option TotalStatement)) := do
  let signature ← match ← imageSignature? f parameters with
    | .error reason => return .error reason
    | .ok none => return .ok none
    | .ok (some signature) => pure signature
  -- no `Nat` total over the dispatcher only
  if signature.kinds.any fun | .nat => true | _ => false then return .ok none
  let module ← match ← ModuleRefinement.of? refinesE with
    | .error reason => return .error reason
    | .ok module => pure module
  let programE := module.program
  -- in `GeneratedRuntime base program dispatcherIds` from the refinement there, or else in
  -- `dispatcher program` from `refinesE`
  let (runtimeE, refinesAtE) := match generated? with
    | some (baseE, refinesAtE) =>
      (mkApp3 (mkConst ``CompCert.V318.Concrete.Runtime.GeneratedRuntime) baseE programE
        (mkConst ``dispatcherIds), refinesAtE)
    | none => (mkApp (mkConst ``dispatcher) programE, refinesE)
  let trueEq := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let theoremE := mkConst ``Source.Claim.totalCorrect_of_closedBody_images
  let refinesHead := #[signature.inputType, signature.resultType, programE, runtimeE,
    mkConst ``dispatcherIds, module.declarations, module.declaration, module.code,
    module.function]
  let refinesStep ← Meta.instantiateForall (← inferType theoremE) refinesHead
  -- mem, value
  let memE ← module.memProof
  let runsE := mkAppN (mkConst ``ModuleCallRefinesAt.allArguments)
    #[programE, runtimeE, mkConst ``dispatcherIds, module.declarations, module.function,
      module.declaration, module.code, refinesAtE, trueEq]
  let valueStep ← instantiateNext (← instantiateNext refinesStep runsE) memE
  let .forallE _ valueDomain _ _ := valueStep | return .error "unexpected statement"
  let valueE ← reflLeaf valueDomain
  let closedStep ← instantiateNext valueStep valueE
  -- closed: the C names of the members, with the header-table functions they call when the
  -- members alone are not closed (`ModuleRefinement.closedNames?`), with no external function
  let stringType := mkConst ``String
  let nilE := mkApp (mkConst ``List.nil [0]) stringType
  let some (namesE, checkE) ← module.closedNames? nilE headerSymbols
    | return .error "the C functions of the module, with or without the header-table functions \
        they call, are not closed under calls into themselves"
  let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) module.first
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificateE]
  let noneE := Expr.lam `external (mkConst ``CompCert.V318.Clight.ExternalFunction)
    (mkConst ``False) .default
  let closedHead := mkAppN (mkConst ``Source.Claim.externalCallsClosed_of_names)
    #[programE, runtimeE, noneE, nilE, namesE, namesNodupE, checkE]
  let .forallE _ externalDomain _ _ ← whnfR (← inferType closedHead)
    | return .error "unexpected statement"
  let externalE ← moduleTotalTheorem?.elabProof
    (← `(fun _ member => (List.not_mem_nil member).elim)) externalDomain
  let closedE := mkApp closedHead externalE
  let closedArgs := (← inferType closedE).getAppArgs
  unless closedArgs.size ≥ 3 do return .error "unexpected closure"
  let closure := #[closedArgs[closedArgs.size - 3]!, closedArgs[closedArgs.size - 2]!,
    closedArgs[closedArgs.size - 1]!]
  let functionalStep ← instantiateNext (← Meta.instantiateForall closedStep closure) closedE
  -- functional
  let .forallE _ functionalDomain _ _ := functionalStep | return .error "unexpected statement"
  let functionalE ← moduleTotalTheorem?.elabProof (← `(fun outside => outside.elim))
    functionalDomain
  let hfunctionStep ← instantiateNext functionalStep functionalE
  -- hfunction: the first name
  let .forallE _ hfunctionDomain _ _ := hfunctionStep | return .error "unexpected statement"
  let hfunctionE ← match ← firstNamedFunction? namesE hfunctionDomain with
    | .error reason => return .error reason
    | .ok proof => pure proof
  -- joinsScoped
  let scopedE := mkApp2 (mkConst ``Source.Claim.joinsScoped_of_bodiesScopedCheck)
    module.declarations trueEq
  let wellFormedStep ← Meta.instantiateForall
    (← instantiateNext (← instantiateNext hfunctionStep hfunctionE) scopedE) #[signature.image]
  let (tail, type) ← match ← signature.proofs f programE runtimeE module.members.length normalize
      wellFormedStep with
    | .error reason => return .error reason
    | .ok proofs => pure proofs
  let value := mkAppN theoremE (refinesHead ++ #[runsE, memE, valueE] ++ closure ++
    #[closedE, functionalE, hfunctionE, scopedE, signature.image] ++ tail)
  match generated? with
  | some (baseE, _) =>
    -- no external function: for every `base`, without `GeneratedRuntime.ExcludesOn base`
    let scope : TotalScope :=
      { runtime := .generatedRuntime, inputs := signature.inputs, output := .scalar }
    return .ok (some ⟨← mkForallFVars #[baseE] type, ← mkLambdaFVars #[baseE] value, scope⟩)
  | none =>
    let scope : TotalScope :=
      { runtime := .dispatcher, inputs := signature.inputs, output := .scalar }
    return .ok (some { type, value, scope })

/-- The docstring of a statement `f.certified.total` of the callee route on an input image
(`calleeImageTotalTheorem?`), in the namespace `ns` of the certificate of `f`, from the refinement
`refinesName`, with the readback equation rewritten when `normalize`. -/
def calleeImageTotalDoc (f ns refinesName : Name) (normalize : Bool := false) : String :=
  let rewritten := if normalize then ", after rewriting its right side with \
    `Tactic.Certify.readbackLemmas`" else ""
  s!"**Lean source → C correctness** (`Source.Claim.TotalCorrect` over `Source.Claim.clightSystem`) in \
    every runtime interface `runtime`: every execution of `clightSystem {ns ++ `program} runtime \
    {ns ++ `function}` from a call on the input image of the arguments `a` of `{f}` built in any \
    memory (`Source.Claim.imageInputs`: the `Option UInt32` as `lean_box(0)` for `none` or a \
    pointer to a constructor block with the field `lean_box(n)` for `some n`, \
    `Concrete.Runtime.objectImage`; the scalar of a `Bool`, an unsigned integer or an \
    enumeration; the tagged word `lean_box(n)` of a natural number `n < 2 ^ 63`) with a call \
    continuation ends, and every outcome at which it ends is the Clight value of the scalar of \
    `{f}` on `a`. From the body validation of `{ns ++ `body_ready}` at `runtime` \
    (`Concrete.Runtime.BodyProfile.everyRuntime`), the refinement of the callee route there \
    (`Closing.Input.CalleeEntryReady.callRefines_linked_at`, which is `{refinesName}` at \
    `EndToEnd.dispatcher {ns ++ `program}`), the Clight function closed under its calls \
    (call-free, or calling the header-table functions linked to it) and the readback equation of \
    the declaration from the source state of the image (checked by the kernel on `none`, on \
    `some n` for a variable `n` and on each constructor of the `Bool` and enumeration \
    parameters{rewritten}) (`Closing.Input.CalleeEntryReady.totalCorrect_of_images`)."

/-- The docstring of a statement `f.certified.total` of the module route on an input image
(`moduleImageTotalTheorem?`), in the namespace `ns` of the certificate of `f`, from the refinement
`refinesName`, with the readback equation rewritten when `normalize`, in the runtime interface
`EndToEnd.dispatcher` only or, when `generated`, in every generated runtime. -/
def moduleImageTotalDoc (f ns refinesName : Name) (normalize : Bool := false)
    (generated : Bool := false) : String :=
  let rewritten := if normalize then ", after rewriting its right side with \
    `Tactic.Certify.readbackLemmas`" else ""
  let program := ns ++ `program
  let (runtimeText, interface, source) := if generated then
      (s!"in the runtime interface `GeneratedRuntime base {program} EndToEnd.dispatcherIds` for \
        every `base` (`EndToEnd.dispatcher {program}` is the one over the empty interface)",
        s!"GeneratedRuntime base {program} EndToEnd.dispatcherIds",
        s!"the refinement of the module route in that runtime interface, from the body \
        validations of the members checked again there \
        (`Concrete.Runtime.BodyProfile.generatedRuntime`, `Closing.moduleCallRefines_linked_at`; \
        `{refinesName}` is the one at `EndToEnd.dispatcher {program}`)")
    else (s!"in the runtime interface `EndToEnd.dispatcher {program}`",
      s!"dispatcher {program}", s!"`{refinesName}`")
  s!"**Lean source → C correctness** (`Source.Claim.TotalCorrect` over `Source.Claim.clightSystem`) \
    {runtimeText}: every execution of \
    `clightSystem {program} ({interface}) {ns ++ `function}` from a call \
    on the input image of the arguments `a` of `{f}` built in any memory \
    (`Source.Claim.imageInputs`: the `Option UInt32` as `lean_box(0)` for `none` or a pointer to \
    a constructor block with the field `lean_box(n)` for `some n`, \
    `Concrete.Runtime.objectImage`; the scalar of a `Bool`, an unsigned integer or an \
    enumeration) with a call continuation ends, and every outcome at which it ends is the \
    Clight value of the scalar of `{f}` on `a`. From {source}, the C functions of the \
    module (with the functions of `lean.h` with a header row that they call, when they are not \
    closed without them) closed under calls into themselves and the readback equation of the \
    declaration under the closed calls of the module from the source state of the image \
    (checked by the kernel on \
    `none`, on `some n` for a variable `n` and on each constructor of the `Bool` and enumeration \
    parameters{rewritten}) (`Source.Claim.totalCorrect_of_closedBody_images`)."

/-- The theorem `totalName` from `statement`, a statement of `calleeImageTotalTheorem?` or
`moduleImageTotalTheorem?` with the readback equation rewritten when its argument is `true`, with
the docstring `doc` of the same argument, and its kernel cost and scope: by `Eq.refl` first, and
when the kernel rejects that, with the rewritten readback equation; `none` when `f` is not a
function of the route, or else why there is none (the reason of a kernel rejection starts with
`kernelRejects`). -/
def imageTotal? (totalName : Name)
    (statement : Bool → Elab.TermElabM (Except String (Option TotalStatement)))
    (doc : Bool → String) : Elab.TermElabM (Except String (Option (KernelCost × TotalScope))) := do
  let attempt (normalize : Bool) :
      Elab.TermElabM (Except String (Option (KernelCost × TotalScope))) :=
    tryFresh
      (do
        match ← statement normalize with
        | .error reason => return .error reason
        | .ok none => return .ok none
        | .ok (some { type, value, scope }) =>
          return .ok (some (← addTheorem totalName type value (doc normalize), scope)))
      fun error => return .error s!"{kernelRejects}{← error.toMessageData.toString}"
  match ← attempt false with
  | .error reason =>
    if reason.startsWith kernelRejects then attempt true
    else return .error reason
  | outcome => return outcome

/-- The theorem `totalName` of `calleeImageTotalTheorem?` with its docstring
(`calleeImageTotalDoc`) (`imageTotal?`). -/
def calleeImageTotal? (f ns totalName refinesName : Name) (parameters : List (Param .impure))
    (callFree : Bool) (headerSymbols : List String) (programE functionE : Expr) :
    Elab.TermElabM (Except String (Option (KernelCost × TotalScope))) :=
  imageTotal? totalName (calleeImageTotalTheorem? f parameters callFree headerSymbols programE
    functionE (mkConst refinesName) ·) (calleeImageTotalDoc f ns refinesName ·)

/-- The theorem `totalName` of `moduleImageTotalTheorem?` with its docstring
(`moduleImageTotalDoc`) (`imageTotal?`). -/
def moduleImageTotal? (f ns totalName refinesName : Name) (parameters : List (Param .impure))
    (headerSymbols : List String := []) :
    Elab.TermElabM (Except String (Option (KernelCost × TotalScope))) :=
  imageTotal? totalName (moduleImageTotalTheorem? f parameters (mkConst refinesName) headerSymbols
    (normalize := ·))
    (moduleImageTotalDoc f ns refinesName ·)

/-- The body validation `bodyReady` (as for `bodyReadyAt`) at the runtime interface
`GeneratedRuntime base program EndToEnd.dispatcherIds`: each profile
`BodyProfile.dispatcher program globals` becomes `BodyProfile.generatedRuntime program base globals`
and each runtime interface `EndToEnd.dispatcher program` becomes
`GeneratedRuntime base program EndToEnd.dispatcherIds` (the same at `base` the empty interface).
The kernel checks the validation again at that runtime interface. -/
def bodyReadyAtGenerated (bodyReady base : Expr) : Expr :=
  bodyReady.replace fun e =>
    if e.isAppOfArity ``CompCert.V318.Concrete.Runtime.BodyProfile.dispatcher 2 then
      some (mkApp3 (mkConst ``CompCert.V318.Concrete.Runtime.BodyProfile.generatedRuntime)
        e.appFn!.appArg! base e.appArg!)
    else if e.isAppOfArity ``EndToEnd.dispatcher 1 then
      some (mkApp3 (mkConst ``CompCert.V318.Concrete.Runtime.GeneratedRuntime) base e.appArg!
        (mkConst ``EndToEnd.dispatcherIds))
    else none

/-- For the refinement `refinesE` of the callee or line route
(`Closing.Input.CalleeReady.callRefines input ready bodyReady`,
`Closing.Input.LineCalleeReady.callRefines`, or their forms `callRefines_linked`), the refinement
of the module of its declaration at `GeneratedRuntime base input.program EndToEnd.dispatcherIds`
for a runtime base `base`: `Closing.Input.CalleeEntryReady.callRefines_linked_at` there, from the
body validation of `bodyReady` there (`bodyReadyAtGenerated`, over `input.linkedFunctions []` by
`linkedNil` without a link); `none` when the refinement is not of those forms. -/
def calleeRefinesAtGenerated? (refinesE : Expr) : MetaM (Option (Expr → MetaM Expr)) := do
  let .const refinesName _ := refinesE | return none
  let some refinesValue := (← getConstInfo refinesName).value? (allowOpaque := true)
    | return none
  let args := refinesValue.getAppArgs
  let forms := [(``Closing.Input.CalleeReady.callRefines, false, false),
    (``Closing.Input.CalleeReady.callRefines_linked, false, true),
    (``Closing.Input.LineCalleeReady.callRefines, true, false),
    (``Closing.Input.LineCalleeReady.callRefines_linked, true, true)]
  let some (line, linked) := forms.findSome? fun (name, line, linked) =>
      if refinesValue.isAppOfArity name (if linked then 5 else 3) then some (line, linked)
      else none
    | return none
  let (inputE, readyE, bodyReadyE) := (args[0]!, args[1]!, args[args.size - 1]!)
  let (linksE, linkedE) := if linked then (args[2]!, args[3]!) else
    (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil)
  let entryE := mkApp2 (mkConst (if line then ``Closing.Input.LineCalleeReady.toCalleeEntryReady
    else ``Closing.Input.CalleeReady.toCalleeEntryReady)) inputE readyE
  let calleeBodyE := mkApp2 (mkConst (if line then ``Closing.Input.LineCalleeReady.calleeBody
    else ``Closing.Input.CalleeReady.calleeBody)) inputE readyE
  let .const bodyReadyName _ := bodyReadyE | return none
  let some bodyReady := (← getConstInfo bodyReadyName).value? (allowOpaque := true)
    | return none
  let idsE := mkConst ``EndToEnd.dispatcherIds
  return some fun baseE => do
    let runtimeE := mkApp3 (mkConst ``CompCert.V318.Concrete.Runtime.GeneratedRuntime) baseE
      (mkApp (mkConst ``Closing.Input.program) inputE) idsE
    let head := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.callRefines_linked_at)
      #[inputE, entryE, calleeBodyE, linksE, linkedE, runtimeE, idsE]
    let .forallE _ domain _ _ ← whnfR (← inferType head) | throwError "unexpected statement"
    let bodyReadyE := bodyReadyAtGenerated bodyReady baseE
    let bodyReadyE ← if linked then pure bodyReadyE else linkedNil inputE bodyReadyE domain
    return mkApp head bodyReadyE

/-- The theorem `totalName` of `calleeTotalTheorem?` in `GeneratedRuntime base program
EndToEnd.dispatcherIds` for every `base` with `GeneratedRuntime.ExcludesOn base`, from the
refinement `refinesName` of the callee or line route at that runtime interface
(`calleeRefinesAtGenerated?`), with its docstring (`calleeTotalDoc`), its kernel cost and scope;
`none` when the refinement is not of the callee or line route, `f` is not a function of
`calleeTotalTheorem?`, or the statement is not elaborated or the kernel rejects it (the caller
then states it in `EndToEnd.dispatcher` only). -/
def calleeGeneratedTotal? (f ns totalName refinesName : Name) (parameters : List (Param .impure))
    (programE functionE declarationE codeE inputE : Expr) :
    Elab.TermElabM (Option (KernelCost × TotalScope)) := do
  let some refinesAt ← calleeRefinesAtGenerated? (mkConst refinesName) | return none
  tryFresh
    (do
      match ← calleeTotalTheorem? f parameters programE functionE declarationE codeE inputE
          (mkConst refinesName) (some refinesAt) with
      | .ok (some { type, value, scope }) =>
        return some (← addTheorem totalName type value (calleeTotalDoc f ns refinesName scope),
          scope)
      | .ok none => return none
      | .error reason =>
        noteDropped (totalName.appendAfter " (at every runtime)") reason
        return none)
    (fun error => do
      stepFails (totalName.appendAfter " (at every runtime)") error
      return none) (keep := Option.isSome)

/-- For the refinement `refinesE` of the module route (`Closing.moduleCallRefines_linked` or
`Closing.moduleCallRefines` applied to the ready callees of the members, as `Module.certify` gives
it), the refinement of the module at `GeneratedRuntime base input.program EndToEnd.dispatcherIds`
for a runtime base `base`: `Closing.moduleCallRefines_linked_at` there, from the body validation of
each member there (`bodyReadyAtGenerated` on the `CalleeBodyReady` theorem of each
`Closing.Input.LineCalleeReady.readyCallee`, over `Closing.moduleLinkedFunctions members []` by
`Closing.moduleLinkedFunctions_nil` without a link); `none` when the refinement is not of those
forms. -/
def moduleRefinesAtGenerated? (refinesE : Expr) : MetaM (Option (Expr → MetaM Expr)) := do
  let .const refinesName _ := refinesE | return none
  let some refinesValue := (← getConstInfo refinesName).value? (allowOpaque := true)
    | return none
  let linked := refinesValue.isAppOfArity ``Closing.moduleCallRefines_linked 10
  unless linked || refinesValue.isAppOfArity ``Closing.moduleCallRefines 8 do return none
  let args := refinesValue.getAppArgs
  let (inputE, membersE) := (args[0]!, args[1]!)
  let (linksE, linkedE, rest) := if linked then (args[2]!, args[3]!, args.extract 4 args.size)
    else (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil,
      args.extract 2 args.size)
  let #[calleesE, notExternE, memberE, memE, valueE, lookupE] := rest | return none
  let env ← getEnv
  -- the body validation of each member, inlined to be checked again at the runtime interface
  let inlined := calleesE.replace fun e =>
    if e.isAppOfArity ``Closing.Input.LineCalleeReady.readyCallee 10 then
      match e.appArg! with
      | .const bodyReadyName _ =>
        ((env.find? bodyReadyName).bind (·.value? (allowOpaque := true))).map
          (mkApp e.appFn! ·)
      | _ => none
    else none
  let functionsE := mkApp (mkConst ``Closing.moduleFunctions) membersE
  let functionsType ← inferType functionsE
  let idsE := mkConst ``EndToEnd.dispatcherIds
  return some fun baseE => do
    let runtimeE := mkApp3 (mkConst ``CompCert.V318.Concrete.Runtime.GeneratedRuntime) baseE
      (mkApp (mkConst ``Closing.Input.program) inputE) idsE
    let calleesAtE := bodyReadyAtGenerated inlined baseE
    -- over `moduleLinkedFunctions members []` without a link
    let calleesAtE ← if linked then pure calleesAtE else do
      let motive := Expr.lam `functions functionsType
        (← kabstract (← inferType calleesAtE) functionsE) .default
      mkEqNDRec motive calleesAtE
        (← mkEqSymm (mkApp (mkConst ``Closing.moduleLinkedFunctions_nil) membersE))
    return mkAppN (mkConst ``Closing.moduleCallRefines_linked_at)
      #[inputE, membersE, linksE, linkedE, runtimeE, idsE, calleesAtE, notExternE, memberE, memE,
        valueE, lookupE]

/-- The theorem `totalName` of the module route in `GeneratedRuntime base program
EndToEnd.dispatcherIds` for every `base` (with `GeneratedRuntime.ExcludesOn base` for a result read
from the final memory), from the refinement `refinesName` of the module route at that runtime
interface (`moduleRefinesAtGenerated?`): the statement of `moduleTotalTheorem?` with its docstring
(`moduleTotalDoc`), or when there is none the statement of `moduleImageTotalTheorem?` with its
docstring (`moduleImageTotalDoc`, `imageTotal?`), with its kernel cost and scope; `none` when the
refinement is not of the module route of `Module.certify`, there is no such statement, or the kernel
or the elaboration rejects it, its heartbeats counted from its own start (`tryFresh`; the caller then
states it in `EndToEnd.dispatcher` only). -/
def moduleGeneratedTotal? (f ns totalName refinesName : Name) (parameters : List (Param .impure))
    (headerSymbols : List String := []) :
    Elab.TermElabM (Option (KernelCost × TotalScope)) := do
  let refinesE := mkConst refinesName
  let before ← Before.now
  let interfaceType := mkConst ``CompCert.V318.Concrete.Runtime.Interface
  tryFresh
    (do
      let some refinesAt ← moduleRefinesAtGenerated? refinesE | return none
      let statement ← withLocalDeclD `base interfaceType fun baseE =>
        withLocalDeclD `excludes
            (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.GeneratedRuntime.ExcludesOn) baseE)
          fun excludesE => do
            moduleTotalTheorem? f parameters refinesE headerSymbols
              (some (baseE, excludesE, ← refinesAt baseE))
      match statement with
      | .ok { type, value, scope } =>
        return some (← addTheorem totalName type value (moduleTotalDoc f ns refinesName scope),
          scope)
      | .error reason =>
        noteDropped (totalName.appendAfter " (at every runtime)") reason
        before.restore
        let image ← imageTotal? totalName
          (fun normalize => withLocalDeclD `base interfaceType fun baseE => do
            moduleImageTotalTheorem? f parameters refinesE headerSymbols normalize
              (some (baseE, ← refinesAt baseE)))
          (moduleImageTotalDoc f ns refinesName · (generated := true))
        match image with
        | .ok (some outcome) => return some outcome
        | .ok none => return none
        | .error reason =>
          noteDropped (totalName.appendAfter " (at every runtime)") reason
          return none)
    (fun error => do
      stepFails (totalName.appendAfter " (at every runtime)") error
      return none) (keep := Option.isSome)

end CertiLean.Tactic.Certify
