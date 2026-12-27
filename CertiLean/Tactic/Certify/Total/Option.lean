/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Dropped
public import CertiLean.EndToEnd.Certify.Total
public import CertiLean.EndToEnd.Claim.Object

/-!
# Lean source → C correctness for an `Option UInt32` argument

`certify` states `f.certified.total` for a declaration `f : Option UInt32 → B` of the object-tag
route that has `f.certified.returns` (an `EndToEnd.ObjectReturns` conjunct for `none` and one for
`some n` at every `n`), when `B` is a scalar result type (`LeanScalar.ofType?`) and the C function
of `f`, with the helpers `lean_obj_tag`, `lean_ptr_tag` and `lean_unbox` if it is not closed alone
and also with those of the field read (`objectFieldHelperNames`) if it is not closed with them,
is closed under calls into itself and the external `lean_is_scalar` (`objectTotalTheorem?`, by
`Source.Claim.totalCorrect_of_objectReturns`). The kernel checks each conjunct at the scalar of
`f none` or `f (some n)` as it stands, else after `simp` with `readbackLemmas` on that scalar (a
`USize` result, whose `USize.toUInt64` the kernel does not reduce on literals).

The statement is over `IsScalarRuntimeLayer.extend base` for every base runtime interface `base`
without a transition of `lean_is_scalar` (`TotalRuntime.isScalarExtension`), with the argument
`o` as `lean_box(0)` or a pointer to a constructor block in the caller's memory
(`Source.Claim.objectInputs`, `TotalRepresentation.optionObject`) and the scalar of the result
(`TotalRepresentation.scalar`).
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta
open CertiLean.EndToEnd

/-- The C names that `objectTotalTheorem?` adds to the C name of the function when the function
is not closed alone: the helpers of `lean_obj_tag` (`Runtime/Header/ObjTag.lean`). -/
def objectHelperNames : List String := ["lean_obj_tag", "lean_ptr_tag", "lean_unbox"]

/-- The C names that `objectTotalTheorem?` adds to `objectHelperNames` when the function is not
closed with them: those of the read of the field of `some x`, `lean_ctor_get` and
`lean_unbox_uint32`, and of their helpers `lean_to_ctor`, `lean_ctor_obj_cptr` and
`lean_ctor_get_uint32`. -/
def objectFieldHelperNames : List String :=
  ["lean_ctor_get", "lean_to_ctor", "lean_ctor_obj_cptr", "lean_unbox_uint32",
    "lean_ctor_get_uint32"]

/-- The proof `proof` of the conjunct `type` (`ObjectReturns program function o r`, under the
binders of `type`) of the returns statement, at the conjunct `goal`
(`ObjectReturns program function o r'`, under the same binders), as an auxiliary theorem the kernel
checks: `proof` itself, else `proof` rewritten along `r = r'`, which `normalizedLeaf` proves under
the binders (`simp` with `readbackLemmas` on `r'`), or `none` when the kernel rejects both. -/
def objectConjunct? (f : Name) (type goal proof : Expr) : MetaM (Option Expr) := do
  let check (value : Expr) (last := true) : MetaM (Option Expr) := try
      some <$> mkConst <$> mkAuxLemmaSync [] goal value
    catch error =>
      -- The proof as it stands mostly has another form than `goal`: only the rewritten one can be at fault.
      if last then stepFails (f.str "returned object") error
      return none
  if let some proofE ← check proof (last := false) then return some proofE
  let rewritten? ← try
      some <$> forallTelescope type fun xs body => do
        let goalBody ← instantiateForall goal xs
        let left := body.appArg!
        let right := goalBody.appArg!
        let equation ← normalizedLeaf f (← mkEq left right)
        let congruence ← mkCongrArg body.appFn! equation
        mkLambdaFVars xs (← mkEqMP congruence (mkAppN proof xs))
    catch error =>
      stepFails (f.str "returned object") error
      pure none
  match rewritten? with
  | some value => check value
  | none => return none

/--
The statement, proof and scope of `f.certified.total` for `f : Option UInt32 → B` with a scalar
result type `B`, from the certified program `programE`, its function `functionE`, the input
`inputE` of the certificate and the proof `returnsE` of `f.certified.returns`, or why there is none.
The kernel checks, each once: the two conjuncts of `returnsE` at `B`'s scalar of `f none` and of
`f (some n)` (`objectConjunct?`, with the scalar of the conjunct rewritten to that of `f` by `simp`
with `readbackLemmas` when the kernel rejects it as it stands), the closure
`Source.Claim.namesClosedCheck` of the C name of `f` (then with `objectHelperNames`, then also with
`objectFieldHelperNames`) under calls into the names and `lean_is_scalar`,
`Source.Claim.isScalarCheck`, and the definition of the first name as `functionE`.
-/
def objectTotalTheorem? (f : Name) (programE functionE inputE returnsE : Expr) :
    Elab.TermElabM (Except String TotalStatement) := do
  let f := specName (← (getEnv : MetaM Environment)) f
  let info ← getConstInfo f
  let fE := mkConst f (info.levelParams.map mkLevelParam)
  let .forallE _ domain resultType _ := info.type.consumeMData
    | return .error "the declaration has no parameter"
  if resultType.hasLooseBVars then return .error "the result type depends on the parameter"
  let uint32 := mkConst ``UInt32
  let optionType := mkApp (mkConst ``Option [Level.zero]) uint32
  unless ← isDefEq domain.consumeMData optionType do
    return .error "the parameter is not of type `Option UInt32`"
  let some scalar ← LeanScalar.ofType? resultType
    | return .error s!"the result type {← ppExpr resultType} is not a scalar type"
  let injE ← scalar.injective
  let resE ← withLocalDeclD `b resultType fun b => mkLambdaFVars #[b] (scalar.encode b)
  -- h: `Option.casesOn` on the two conjuncts of `f.certified.returns`
  let some (noneType, someType) := (← inferType returnsE).and?
    | return .error "unexpected returns statement"
  let noneE := mkApp3 (mkConst ``And.left) noneType someType returnsE
  let someE := mkApp3 (mkConst ``And.right) noneType someType returnsE
  let motiveAt (o : Expr) : Expr := mkAppN (mkConst ``ObjectReturns)
    #[programE, functionE, o, scalar.encode (mkApp fE o)]
  let motive ← withLocalDeclD `o optionType fun o => mkLambdaFVars #[o] (motiveAt o)
  let noneGoal := motiveAt (mkApp (mkConst ``Option.none [Level.zero]) uint32)
  let someGoal ← withLocalDeclD `n uint32 fun n =>
    mkForallFVars #[n] (motiveAt (mkApp2 (mkConst ``Option.some [Level.zero]) uint32 n))
  let some noneProof ← objectConjunct? f noneType noneGoal noneE
    | return .error s!"the kernel does not identify the result of the `none` conjunct of the \
        returns statement with the scalar of `{f} none`, as it stands or after `simp` with \
        `readbackLemmas`"
  let some someProof ← objectConjunct? f someType someGoal someE
    | return .error s!"the kernel does not identify the result of the `some n` conjunct of the \
        returns statement with the scalar of `{f} (some n)`, as it stands or after `simp` with \
        `readbackLemmas`"
  let hE ← withLocalDeclD `o optionType fun o => do
    mkLambdaFVars #[o] (mkAppN (mkConst ``Option.casesOn [Level.zero, Level.zero])
      #[uint32, motive, o, noneProof, someProof])
  -- closed: the C name of `f`, then with the helpers of `lean_obj_tag`, then also with those of
  -- the field read
  let stringType := mkConst ``String
  let trueEq := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let externalsE ← mkListLit stringType [mkStrLit "lean_is_scalar"]
  let nameE := mkApp (mkConst ``EmitC.Surface.FunctionDefinition.name)
    (mkApp (mkConst ``Closing.Input.definition) inputE)
  let mut closure? : Option (Expr × Expr) := none
  for extra in [[], objectHelperNames, objectHelperNames ++ objectFieldHelperNames] do
    let namesE ← mkListLit stringType (nameE :: extra.map mkStrLit)
    let checkType ← mkEq
      (mkAppN (mkConst ``Source.Claim.namesClosedCheck) #[programE, externalsE, namesE])
      (mkConst ``Bool.true)
    let checked? ← try
        some <$> mkAuxLemmaSync [] checkType trueEq
      catch error =>
        stepFails (f.str "functions of the program") error
        pure none
    if let some checkName := checked? then
      closure? := some (namesE, mkConst checkName)
      break
  let some (namesE, closedE) := closure?
    | return .error "the C function, alone, with `lean_obj_tag`, `lean_ptr_tag` and \
        `lean_unbox`, or also with `lean_ctor_get`, `lean_to_ctor`, `lean_ctor_obj_cptr`, \
        `lean_unbox_uint32` and `lean_ctor_get_uint32`, is not closed under calls into itself \
        and `lean_is_scalar`"
  let isScalarType ← mkEq (mkApp (mkConst ``Source.Claim.isScalarCheck) programE)
    (mkConst ``Bool.true)
  let some isScalarE ← (try
        some <$> mkConst <$> mkAuxLemmaSync [] isScalarType trueEq
      catch error =>
        stepFails (f.str "lean_is_scalar of the program") error
        pure none)
    | return .error "the program does not define `lean_is_scalar` as `AdaptedHeader.isScalar`"
  let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) inputE
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificateE]
  let namedDomain := mkAppN (mkConst ``Source.Claim.NamedFunctions) #[programE, namesE, functionE]
  let namedE ← match ← firstNamedFunction? namesE namedDomain with
    | .error reason => return .error reason
    | .ok proof => pure proof
  let theoremE := mkConst ``Source.Claim.totalCorrect_of_objectReturns
  let given := #[resultType, programE, functionE, resE, injE, fE, hE, namesE, namesNodupE,
    closedE, isScalarE, namedE]
  let type ← Core.betaReduce (← Meta.instantiateForall (← inferType theoremE) given)
  let scope : TotalScope :=
    { runtime := .isScalarExtension, inputs := [.optionObject], output := .scalar }
  return .ok ⟨type, mkAppN theoremE given, scope⟩

/-- The docstring of a statement `f.certified.total` of `objectTotalTheorem?` in the namespace `ns`
of the certificate of `f`, from `returnsName`. -/
def objectTotalDoc (f ns returnsName : Name) : String :=
  s!"**Lean source → C correctness** (`Source.Claim.TotalCorrect` over `Source.Claim.clightSystem`) in \
    `IsScalarRuntimeLayer.extend base` for every base runtime interface `base` without a \
    transition of `lean_is_scalar`: every execution of `clightSystem {ns ++ `program} \
    (IsScalarRuntimeLayer.extend base) {ns ++ `function}` from a call on the C representation \
    `(objectArgument m o).2` of `o : Option UInt32` from the memory `(objectArgument m o).1` \
    (`Source.Claim.objectInputs`: `lean_box(0)` for `none`, a fresh constructor block with the \
    field `lean_box(n)` for `some n`), for every memory `m`, with a call continuation, ends, and \
    every value at which it ends is the Clight value of the scalar of `{f} o` \
    (`Tactic.Certify.LeanScalar.encode`). From `{returnsName}` and the closure of the C function, \
    with `lean_obj_tag`, `lean_ptr_tag` and `lean_unbox` if it is not closed alone and also with \
    `Tactic.Certify.objectFieldHelperNames` if it is not closed with them, under calls into itself \
    and `lean_is_scalar` (`Source.Claim.totalCorrect_of_objectReturns`)."

end CertiLean.Tactic.Certify
