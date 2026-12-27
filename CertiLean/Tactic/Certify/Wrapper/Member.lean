/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.EndToEnd.Closing.Counted.WrapperChain

public import CertiLean.EndToEnd.Closing.Counted.ShapedMembers
public import CertiLean.EndToEnd.Closing.Counted.WrapperChain
public import CertiLean.Tactic.Certify.Shaped

/-!
# The callee of the wrapper route over a member with self tail calls

The wrapper route takes a body `let y := g arguments; return x` whose callee `g` is itself a body
of the counted route over one more member `h` of the module: the body of `g` is an object `cases`
on a parameter of `g`, every call of `h` in it passes, at the parameter of the object `cases` of
`h`, that parameter or a local bound to an object field of it at a recursive position of the tree
shape of `h` (`Module.treeLocals`), and `h` is a candidate of the shaped route with self tail
calls (`Shaped.tailCandidate?`, counted). The claim of `g` at the module of `h` is
`Closing.Input.countedShapedModuleCallRefines_of_validateCountedShapedMember` over the claim of `h`
(`CountedShapedCallRefines.moduleCallRefines_of_nonvoid`); `memberCandidate?` finds the member and
the parameter.
-/

public meta section

namespace CertiLean.Tactic.Certify.Wrapper

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.EmitC
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap (ObjectShape)

/-- The member of the module of a callee `g` of the wrapper route whose claim the claim of `g`
uses (`memberCandidate?`): its name, its position in the evaluation, the parameter of `g` that the
object `cases` of `g` reads, the candidate of the shaped route with self tail calls of the member,
and the locals of the body of `g` bound to object fields of the parameter at the recursive
positions of the tree shape of the member. Every call of the member passes the parameter or one of
those locals at the parameter of its own object `cases`. -/
structure MemberCandidate where
  /-- The name of the member `h`. -/
  inner : Name
  /-- The position of `h` in the evaluation. -/
  position : Nat
  /-- The parameter of `g` that its object `cases` reads. -/
  argument : FVarId
  /-- The candidate of the shaped route with self tail calls in the body of `h`. -/
  tail : Shaped.Candidate
  /-- The locals of the body of `g` bound to an object field of `argument` at a recursive position
  of the tree shape of `h`, or of such a local again (`Module.treeLocals`). -/
  fields : List FVarId := []

/-- Whether the `let` `declaration` passes a local of `locals` at the parameter at `position` when
it is a full application of `callee`; every other `let` holds. -/
def passesAt (callee : Name) (position : Nat) (locals : List FVarId)
    (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .fap name arguments =>
    name != callee || match arguments[position]? with
      | some (.fvar x) => locals.contains x
      | _ => false
  | _ => true

/-- The member of the module of the definition `g` at the position `j` of the evaluation
`evaluation` (see the module documentation), or `none`: the module of `g` is `g` and one more
definition `h` (`Module.members?`); the body of `g` is an object `cases` on a parameter of `g`,
no parameter of `g` is void, and every full application of `h` in the body passes, at the
parameter of the object `cases` of `h` (`passesAt`), that parameter or a local of
`MemberCandidate.fields`: bound to an object field of it at a recursive position of the tree
shape of `h`, or of such a local again (`Module.treeLocals` at the positions of
`Shaped.Candidate.trees`); `h` is a counted candidate of the shaped route with self tail calls
(`Shaped.tailCandidate?`) with the tree shape, the object `cases` of `g` is on the inductive type
of that shape, and the body of `h` does not call `g` (`bodiesCallBesides`). -/
def memberCandidate? (evaluation : Evaluation) (g : Name) (j : Nat) :
    MetaM (Option MemberCandidate) := do
  let some [first, position] := Module.members? evaluation j | return none
  unless first == j do return none
  let some member := evaluation.definitions[j]? | return none
  let some other := evaluation.definitions[position]? | return none
  let .code code := member.declaration.value | return none
  let .cases cases := code | return none
  let argument := cases.discr
  unless member.declaration.params.any (·.fvarId == argument) do return none
  if member.declaration.params.any (·.type.isVoid) then return none
  let some tail ← Shaped.tailCandidate? other.declaration | return none
  unless tail.counted && tail.treeEntries.isEmpty do return none
  -- The object `cases` of `g` is on the inductive type of the tree shape of `h`: the type of its
  -- first constructor alternative (the `typeName` of an impure `cases` is the IR type).
  let mine? := cases.alts.toList.findSome? (fun alternative => match alternative with
    | .ctorAlt info _ _ => some info
    | _ => none)
  let some mine := mine? | return none
  let some theirs := tail.constructors.head? | return none
  let some (.ctorInfo own) := (← getEnv).find? mine.name | return none
  let some (.ctorInfo info) := (← getEnv).find? theirs.name | return none
  unless own.induct == info.induct do return none
  let some index := other.declaration.params.findIdx? (·.fvarId == tail.discriminant)
    | return none
  let inner := other.declaration.name
  let recursive := (tail.trees.head?.map (·.2)).getD []
  let fields := Module.treeLocals recursive [argument] code
  unless letsAll (passesAt inner index (argument :: fields)) code &&
      bodiesCallBesides g [other.declaration] do
    return none
  return some { inner, position, argument, tail, fields }

/-- The claim `innerF.certified.refines` of the callee `g` at the position `j` of the evaluation of
`module`, whose constants `input`, `ready`, `function`, `declaration` and `code` under
`innerF.certified` exist, at the module of its member `member` (`memberCandidate?`): the input of
`h` and its readiness under `innerF.certified.callee.h`, the shaped route of `h` with self tail
calls there (`Shaped.certify?`), the shape context `innerF.certified.shapes` that claims the shape
of the parameter of the object `cases` of `h` for the parameter `member.argument` and for the
locals of `member.fields`, the shape checker on the body of `g` (`innerF.certified.shapes_checked`)
and the validator on its witness (`innerF.certified.shaped_check`; with locals of `member.fields`,
the witness of `Shaped.tailWitnessAt` at them), each by one kernel evaluation,
then `Closing.Input.countedShapedModuleCallRefines_of_validateCountedShapedMember` over the claim
of `h` at its module (`CountedShapedCallRefines.moduleCallRefines_of_nonvoid`). `none` when the
validator rejects every witness. -/
def certifyCountedMember? (hooks : Module.Hooks) (module : Module.Context) (innerF : Name)
    (j : Nat) (member : MemberCandidate) : TermElabM (Option Shaped.Outcome) := do
  let innerNs := innerF ++ `certified
  let gInputE := mkConst (innerNs ++ `input)
  let gReadyE := mkConst (innerNs ++ `ready)
  let h := member.inner
  let trueRefl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  -- `h`: its input, its readiness and its constants under `innerF.certified.callee.h`.
  let memberContext := { module with f := innerF, members := [j, member.position] }
  let (name, hNs, hInputE) ← Module.addMemberInput hooks memberContext true member.position
  unless name == h do throwError "wrapper: the member at {member.position} is not {h}"
  let hReadyName := hNs ++ `ready
  let hReady ← Module.addLineReady hooks memberContext h hReadyName hInputE
  for (suffix, projection, text) in [(`function, ``Closing.Input.function, "Clight function"),
      (`declaration, ``Closing.Input.declaration, "impure LCNF declaration"),
      (`code, ``Closing.Input.code, "impure LCNF body")] do
    let value := mkApp (mkConst projection) hInputE
    hooks.addDefinition (hNs ++ suffix) (← inferType value) value
      s!"The {text} of the C definition of `{h}`, which `{innerF}` calls."
  let some hOutcome ← Shaped.certify? hooks
      { f := h, line := true, candidate := member.tail, inputE := hInputE,
        functionE := mkConst (hNs ++ `function), declarationE := mkConst (hNs ++ `declaration),
        codeE := mkConst (hNs ++ `code), readyName := hReadyName,
        refinesName := hNs ++ `refines, ns? := some hNs }
    | throwError "wrapper: the shaped route does not take the body of {h}"
  unless hOutcome.counted do throwError "wrapper: the claim of {h} is not counted"
  -- `g`: its inline-closure proof, the signature of the module of `h` and its shape context.
  let inlineName := innerNs ++ `inline_closure
  let inline ← hooks.addTheorem inlineName
    (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) gInputE) (mkConst ``Bool.true))
    trueRefl
    s!"The input `{innerNs ++ `input}` of `{innerF}` is evaluated with the inline-closure header \
      (`Config.lp64InlineClosure`)."
  let hShapesE := mkConst hOutcome.shapesName
  let noShape := mkApp (mkConst ``Option.none [.zero]) (mkConst ``ObjectShape)
  let signatureE ← withLocalDeclD `name (mkConst ``Name) fun name => do
    pure (mkApp2 (mkConst ``CertiLean.Simulation.Concrete.Heap.ShapeSignature.mk)
      (← mkLambdaFVars #[name] hShapesE) (← mkLambdaFVars #[name] noShape))
  let shapesName := innerNs ++ `shapes
  let claimE := mkApp hShapesE (mkApp (mkConst ``FVarId.mk) (toExpr member.tail.discriminant.name))
  let shapesValue ← withLocalDeclD `localId (mkConst ``FVarId) fun localId => do
    let mut value := noShape
    for x in (member.argument :: member.fields).reverse do
      let test ← mkAppM ``BEq.beq #[localId, mkApp (mkConst ``FVarId.mk) (toExpr x.name)]
      value ← mkAppM ``cond #[test, claimE, value]
    mkLambdaFVars #[localId] value
  let (fieldsText, verb) := if member.fields.isEmpty then ("", "has") else
    (s!" and the locals {", ".intercalate (member.fields.map fun x => s!"`{x.name}`")} bound \
      to its object fields at the recursive positions of that shape", "have")
  hooks.addDefinition shapesName (← inferType hShapesE) shapesValue
    s!"The shape context of `{innerF}` at the module of `{h}`: the parameter \
      `{member.argument.name}`{fieldsText}, which `{innerF}` passes at the parameter \
      `{member.tail.discriminant.name}` of `{h}`, {verb} the shape that `{hOutcome.shapesName}` \
      claims for that parameter; no other local has a shape."
  let theoremName := ``Closing.Input.countedShapedModuleCallRefines_of_validateCountedShapedMember
  let unexpected := m!"wrapper: unexpected statement of {theoremName}"
  let premise (partialE : Expr) : MetaM Expr := do
    let .forallE _ premise _ _ ← whnfR (← inferType partialE) | throwError unexpected
    return premise
  let mut partialE := mkAppN (mkConst theoremName)
    #[gInputE, mkConst inlineName, signatureE, mkConst shapesName]
  -- The generated callee of `g` and its base context, declaration, body and lowering, by `rfl`.
  let #[programE, runtimeE] := (← premise partialE).getAppArgs | throwError unexpected
  let calleeE ← Module.generatedCalleeE true gInputE gReadyE programE runtimeE
  partialE := mkApp partialE calleeE
  for _ in [0:4] do
    let some (_, _, right) := (← premise partialE).eq? | throwError unexpected
    partialE := mkApp partialE (← mkEqRefl right)
  -- `h`, its body, its function and the function map of `h`.
  let hDeclE := mkConst (hNs ++ `declaration)
  let inputsE ← mkListLit (mkConst ``Closing.Input) [hInputE]
  let functionsE := mkApp (mkConst ``Closing.moduleFunctions) inputsE
  partialE := mkAppN partialE
    #[hDeclE, mkConst (hNs ++ `code), mkConst (hNs ++ `function), functionsE]
  -- The claim of `h` at its module, then `value`, `nonvoid`, `lookup`, `primitiveFunctions`,
  -- `moduleChecked` and `primResults`.
  let hClaimE ← mkAppM ``CountedShapedCallRefines.moduleCallRefines_of_nonvoid
    #[mkConst (hNs ++ `refines)]
  let hClaimE := mkApp hClaimE (← mkDecideProof (← premise hClaimE))
  partialE := mkApp partialE hClaimE
  let some (_, _, valueRight) := (← premise partialE).eq? | throwError unexpected
  partialE := mkApp partialE (← mkEqRefl valueRight)
  partialE := mkApp partialE (← mkDecideProof (← premise partialE))
  let some (_, _, lookupRight) := (← premise partialE).eq? | throwError unexpected
  partialE := mkApp partialE (← mkEqRefl lookupRight)
  partialE := mkApp partialE (← mkDecideProof (← premise partialE))
  partialE := mkApp partialE (mkConst (hNs ++ `module_checked))
  let primResultsE ← forallTelescope (← premise partialE) fun binders body => do
    let some (_, _, right) := body.eq? | throwError unexpected
    mkLambdaFVars binders (← mkExpectedTypeHint (← mkEqRefl right) body)
  partialE := mkAppN partialE #[primResultsE, noShape]
  -- `codeShapeOk` on the body of `g`, by one kernel evaluation.
  let shapesCheckedName := innerNs ++ `shapes_checked
  let shapesChecked ← hooks.addTheorem shapesCheckedName (← premise partialE) trueRefl
    s!"The body `{innerNs ++ `code}` of `{innerF}` passes the shape checker (`codeShapeOk`) at \
      the module of `{h}`, the signature that claims `{hOutcome.shapesName}` at every name and \
      no result shape, and the shape context `{shapesName}`: one kernel evaluation to `true`."
  partialE := mkApp partialE (mkConst shapesCheckedName)
  -- The call table of `h` and the witness of the validator.
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none,
      mkApp (mkConst ``Closing.Input.programCertificate) gInputE]
  let hMember : Module.Member :=
    { name := h, input := hInputE, ready := mkConst hReadyName, bodyReady := hNs ++ `body_ready }
  let targetType := mkApp2 (mkConst ``CallTarget) programE functionsE
  let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
    (← mkListLit targetType ((← Module.memberTargets #[hMember] functionsE namesNodupE) programE))
  partialE := mkApp partialE moduleE
  let checkedOf (witnessE : Expr) : MetaM Expr := do
    let .forallE _ checkedType _ _ ←
        whnfR (← Meta.instantiateForall (← inferType partialE) #[witnessE])
      | throwError unexpected
    return checkedType
  let profileE ← withLocalDeclD `witness (mkConst ``ShapedWitness) fun witness => do
    let some (_, validated, _) := (← checkedOf witness).eq? | throwError unexpected
    let arguments := validated.getAppArgs
    unless validated.isAppOf ``BodyModule.validateCountedShapedWith && arguments.size ≥ 10 do
      throwError unexpected
    return arguments[arguments.size - 8]!
  let declarationsE ← mkListLit (mkApp (mkConst ``Decl) (mkConst ``Purity.impure)) [hDeclE]
  let search : Body.SearchContext :=
    { profile := profileE, module := moduleE, P := declarationsE, callee := calleeE,
      targetNames := #[some h], checkNodes := false, counted := true }
  let checkName := innerNs ++ `shaped_check
  -- With locals of `member.fields`, an arm with object projections and then a `cases` on one of
  -- its reads or on one of those locals has its own `value` and `objectTag` nodes
  -- (`Shaped.tailWitnessAt`).
  let gDeclaration? := module.evaluation.definitions[j]?.map (·.declaration)
  let mut found : Option (Expr × Format × Nat) := none
  for checkNodes in [false, true] do
    if found.isSome then break
    let witness? ← match gDeclaration?, member.fields.isEmpty with
      | some gDeclaration, false =>
          if let .code gCode := gDeclaration.value then
            Shaped.tailWitnessAt member.fields { search with checkNodes } gDeclaration.name gCode
          else pure none
      | _, _ => Shaped.shapedWitness { search with checkNodes } (mkConst (innerNs ++ `code))
    let some (witnessE, text) := witness? | continue
    found := (← attempt? (limits := false) (do
        hooks.addTheorem checkName (← checkedOf witnessE) trueRefl
          s!"The body `{innerNs ++ `code}` of `{innerF}` passes the shaped validator on the \
            witness `{text}`: one kernel evaluation of \
            `BodyModule.validateCountedShapedWith false` to `true` for the profile \
            `BodyProfile.header` at the arities of the declaration of `{h}`, the call table of \
            its function, the object-tag layer `ObjectTagLayer.header`, the shape context \
            `{shapesName}` and the generated callee of `{innerNs ++ `ready}`.")
      fun error => stepFails checkName error).map
        ((witnessE, text, ·))
  let some (witnessE, text, checkHeartbeats) := found | return none
  partialE := mkAppN partialE #[witnessE, mkConst checkName]
  let refinesName := innerNs ++ `refines
  let refines ← hooks.addTheorem refinesName (← instantiateMVars (← inferType partialE)) partialE
    s!"The Clight function of `{innerF}` refines its impure LCNF body in the model of the closed \
      calls of the declaration of `{h}` over the top-half primitives \
      (`CountedShapedModuleCallRefines`, compiler IR → C refinement): `{theoremName}` over the claim \
      `{hNs ++ `refines}` of `{h}` at its module and `{checkName}`."
  return some
    { shapesName, witness := toString text, counted := true
      theorems := #[(hReadyName, hReady)] ++ hOutcome.theorems ++
        #[(inlineName, inline), (shapesCheckedName, shapesChecked), (checkName, checkHeartbeats),
          (refinesName, refines)] }

end CertiLean.Tactic.Certify.Wrapper
