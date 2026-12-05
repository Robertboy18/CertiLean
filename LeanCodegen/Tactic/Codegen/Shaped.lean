/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Closing.ShapedLinked
import LeanCodegen.Tactic.Codegen.Module

/-!
# The shaped route of `certify_codegen`

A body of the validator route (`Closing.Input.CalleeReady`) or of its line route
(`Closing.Input.LineCalleeReady`) is a candidate of the shaped route (`candidate?`) when it is
leading `let`s and reference-count steps followed by one object `cases` on a parameter whose
alternatives are constructor alternatives, at least one, and at most one default alternative, the
last. The emitter lowers it to an `if` on `lean_obj_tag` for two alternatives and to a `switch` on
`lean_obj_tag` otherwise (`caseAlternativesUseSwitch`); `BodyModule.validateShaped_sound` takes
both (`ShapedBodyReady.objectTagIf`, `ShapedBodyReady.objectTagSwitch`). Its arms have no `cases`
on an object, and the search without node checks and without call targets, or with the functions of
`lean.h` with a header row as call targets, leaves no hole in it.
`certify_codegen` evaluates a candidate with the inline-closure header
(`Config.lp64InlineClosure`), whose `lean_obj_tag` the C code of the `cases` calls, and `certify?`
adds

* `f.codegen.inline_closure`: the input is evaluated with that header;
* `f.codegen.shapes`: the shape context that claims, for the parameter, the constructor shape with
  the layouts of the constructors of the alternatives, and nothing for the other locals; for a
  `cases` with a default alternative, the layouts of all the constructors of its inductive type,
  in the order of their tags, as the compiler computed them (`Lean.Compiler.LCNF.getCtorLayout`);
* `f.codegen.shapes_constructors`, for a `cases` with a default alternative: the shape context
  claims those layouts for the parameter, and the tag (`ctorIdx`) of every value of the inductive
  type, at universe 0, is the tag of one of them, proved by `cases` on the value; so the default
  arm is taken exactly for the constructors of the type other than those of the constructor
  alternatives;
* `f.codegen.shaped_check`: `BodyModule.validateShaped` is `true`, by one kernel evaluation, on
  the witness of the body (`value` for a `let`, `rc` for a reference-count step, then `objectTag`
  with the witnesses of `Body.search` of the arms), for the profile `BodyProfile.header`, the
  empty call table, the object-tag layer `ObjectTagLayer.header`, the shape context, the module
  `[declaration]`, no shaped calls and the generated callee of the input;
* `f.codegen.refines`: `ShapedCallRefines` of the input's Clight function over the program and
  runtime of that header (`Closing.Input.shapedCallRefines_of_validateShaped` at the generated
  callee of the input).

On the module route, the arms may call the other definitions that the body reaches
(`Module.members?`): the search of `candidate?` and of the arms has one call target per callee,
`Module.shapedMembers` adds the callees' inputs, readiness and `CalleeBodyReady` theorems over the
program of the inline-closure header, `f.codegen.shaped_check` is for the module of the callees
and their call table, and `f.codegen.refines` is `ShapedModuleCallRefines` over the declarations
of the callees (`Closing.Input.shapedModuleCallRefines_of_validateShaped`). `f` is not a member of
that module, so no callee may call `f`.

Without other callees, the arms may call the functions of `lean.h` with a header row that the C
file defines (`Candidate.headerCalls`): the search has one call target per such function,
`f.codegen.shaped_check` is for the call table of their targets over the lookup of the links
`f.codegen.links`, and `f.codegen.refines` comes from
`Closing.Input.shapedCallRefines_of_validateShaped_linked` at the generated callee of `ready`.

The claim is at level 1, with the premises `premises` at the entry. The route states no total.
`certify?` returns `none`, with the environment restored, when the kernel rejects the check on
the witness without node checks and on the witness with node checks.
-/

namespace LeanCodegen.Tactic.Codegen.Shaped

open Lean Meta Elab
open Lean.Compiler.LCNF
open LeanCodegen.EndToEnd
open LeanCodegen.EmitC
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Simulation.Concrete.Heap (ShapeContext ObjectShape ConstructorLayout)

/-- The premises of the claim of the shaped route at the entry (`ShapedCallRefines`), as the
report states them, for the shape context `shapes`. -/
def premises (shapes : Name) : String :=
  s!"ParametersShaped {shapes} at the entry: each argument has the shape that {shapes} claims \
    for its parameter (a tagged payload below UInt32.size, or the address of a heap object whose \
    constructor payload has one of the claimed layouts); HeapBelowNext at the entry: every \
    address of the source heap is below its allocation frontier"

/-- The object `cases` of a candidate of the shaped route: its discriminant, a parameter, the
constructors whose layouts the shape context claims for it, in order, and, for a `cases` with a
default alternative, its inductive type. -/
structure Candidate where
  /-- The parameter the `cases` is on. -/
  discriminant : FVarId
  /-- The constructors of the alternatives, or, for a `cases` with a default alternative, all the
  constructors of its inductive type, in the order of their tags. -/
  constructors : List CtorInfo
  /-- The inductive type of a `cases` with a default alternative; `none` for a `cases` of
  constructor alternatives only. -/
  defaultType? : Option Name := none
  /-- Whether the search of the arms has the functions of `lean.h` with a header row as its call
  targets (`candidate?` with `headerNames`). -/
  headerCalls : Bool := false

/-- The `cases` of `code` after its leading `let`s and reference-count steps. -/
def leadingCases? : Code .impure → Option (Cases .impure)
  | .let _ next | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => leadingCases? next
  | .cases cases => some cases
  | _ => none

/-- Whether every `cases` of `code` is on a local that a `let` above it in `code`, or in
`scalars`, binds at a type that is not an object type (`Direct.isObjectType`). -/
partial def scalarCasesOnly (scalars : Array FVarId) : Code .impure → Bool
  | .let declaration next =>
      scalarCasesOnly
        (if Direct.isObjectType declaration.type then scalars else scalars.push declaration.fvarId)
        next
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => scalarCasesOnly scalars next
  | .cases cases =>
      scalars.contains cases.discr && cases.alts.all (scalarCasesOnly scalars ·.getCode)
  | _ => true

/-- The layouts of the constructors of the inductive type `typeInfo`, in the order of its
constructors, as the compiler computed them, from its cache (`getCtorLayout`); `none` when the
cache lacks one of them. Lean's compiler fills the cache when it compiles the type
(`compileInductives`); certify's environment has, for a type of the module it certifies, the
layouts of certify's compilation of the module (`LeanCodegenCertify.addDependencies`). -/
def ctorLayouts? (typeInfo : InductiveVal) : CoreM (Option (List CtorLayout)) :=
  try some <$> typeInfo.ctors.mapM getCtorLayout catch _ => pure none

/-- The candidate of the shaped route in the body `code` of a declaration with the parameters
`parameters` (see the module documentation), with the call targets `targetNames` of the search,
or, when there are none and that search leaves a hole, the functions `headerNames` of `lean.h`
with a header row (`Candidate.headerCalls`), or `none`. -/
def candidate? (parameters : Array (Param .impure)) (code : Code .impure)
    (targetNames : Array (Option Name) := #[]) (headerNames : Array (Option Name) := #[]) :
    MetaM (Option Candidate) := do
  let some cases := leadingCases? code | return none
  let some parameter := parameters.find? (·.fvarId == cases.discr) | return none
  unless Direct.isObjectType parameter.type do return none
  let mut constructors := #[]
  let mut defaultType? := none
  let alternatives := cases.alts.toList
  if alternatives.isEmpty then return none
  match alternatives.getLast? with
  | some (.default _) =>
      -- The default arm is taken for every constructor of the inductive type without a
      -- constructor alternative, so the shape context claims the layouts of all of them, as the
      -- compiler computes them (`ctorLayouts?`).
      let named := alternatives.dropLast
      let some (.ctorAlt first _ _) := named.head? | return none
      let some (.ctorInfo constructor) := (← getEnv).find? first.name | return none
      let some (.inductInfo typeInfo) := (← getEnv).find? constructor.induct | return none
      unless (← getEnv).contains (typeInfo.name ++ `ctorIdx) do return none
      let some layouts ← ctorLayouts? typeInfo | return none
      constructors := layouts.toArray.map (·.ctorInfo)
      for alternative in named do
        let .ctorAlt info _ _ := alternative | return none
        unless constructors.contains info do return none
      unless constructors.toList.map (·.cidx) == List.range constructors.size do return none
      defaultType? := some typeInfo.name
  | _ =>
      for alternative in alternatives do
        let .ctorAlt info _ _ := alternative | return none
        constructors := constructors.push info
  unless cases.alts.all (scalarCasesOnly #[] ·.getCode) do return none
  let .ok codeE := Quote.quoteCode code | return none
  let unused := mkConst ``Unit.unit
  let context : Body.SearchContext :=
    { profile := unused, module := unused, P := unused, callee := unused, targetNames,
      checkNodes := false }
  let (_, holes) ← (Body.search context codeE).run #[]
  let mut headerCalls := false
  unless holes.isEmpty do
    unless targetNames.isEmpty && !headerNames.isEmpty do return none
    let (_, holes) ← (Body.search { context with targetNames := headerNames } codeE).run #[]
    unless holes.isEmpty do return none
    headerCalls := true
  return some
    { discriminant := cases.discr, constructors := constructors.toList, defaultType?, headerCalls }

/-- The data of the route for `f`. The constants `input`, `ready`, `program`, `function`,
`declaration` and `code` under `f.codegen` exist, `input` is evaluated with the inline-closure
header, and `ready` is the `LineCalleeReady` of `input` when `line` holds and its `CalleeReady`
otherwise. -/
structure Context where
  /-- The declaration. -/
  f : Name
  /-- Whether the body is on the line route. -/
  line : Bool
  /-- The object `cases` of the body. -/
  candidate : Candidate
  /-- `f.codegen.input`. -/
  inputE : Expr
  /-- `f.codegen.function`. -/
  functionE : Expr
  /-- `f.codegen.declaration`. -/
  declarationE : Expr
  /-- `f.codegen.code`. -/
  codeE : Expr
  /-- `f.codegen.ready`. -/
  readyName : Name
  /-- `f.codegen.refines`. -/
  refinesName : Name
  /-- On the module route, the callees of `f` (`Module.shapedMembers`) from the input of `f` and
  its inline-closure proof; `none` for a call-free body. -/
  module? : Option (Expr → Expr → TermElabM Module.ShapedMembers) := none
  /-- The namespace of the constants of the route; `none` for `f.codegen`. The wrapper route
  (`Wrapper.certify?`) certifies its callee `g` under `f.codegen.callee.g`. -/
  ns? : Option Name := none
  /-- For a candidate with header calls (`Candidate.headerCalls`), the names of the functions of
  `lean.h` with a header row, their call targets over a program, a function map and the distinct
  definition names of the program, and the links `f.codegen.links` with the proof that each is
  linked to its row or its narrow conversion (`Header.ExternLink`). -/
  headerNames : Array (Option Name) := #[]
  headerTargets : Expr → Expr → Expr → List Expr := fun _ _ _ => []
  links? : Option (Expr × Expr) := none

/-- The theorems of the route and the kernel's heartbeats of each. -/
structure Outcome where
  /-- `f.codegen.shapes`. -/
  shapesName : Name
  /-- The short form of the witness. -/
  witness : String
  /-- The theorems the route adds and the kernel's heartbeats of each. -/
  theorems : Array (Name × Nat)

/-- The witness of `ShapedWitness` of the body `code`, with its short form: `value` for a `let`,
`rc` for an `inc` or a `dec`, then `objectTag` on the `cases`, whose arms are the witnesses of
`Body.search` under `search`; `none` when the search leaves a hole in an arm or the body has
another node. -/
partial def shapedWitness (search : Body.SearchContext) (code : Expr) :
    MetaM (Option (Expr × Format)) := do
  let head ← Body.kernelWhnf code
  match head.getAppFnArgs with
  | (``Code.let, #[_, _, next]) =>
      let some (witness, text) ← shapedWitness search next | return none
      return some (mkApp (mkConst ``ShapedWitness.value) witness, "value (" ++ text ++ ")")
  | (``Code.inc, #[_, _, _, _, _, next, _]) | (``Code.dec, #[_, _, _, _, _, _, next, _]) =>
      let some (witness, text) ← shapedWitness search next | return none
      return some (mkApp (mkConst ``ShapedWitness.rc) witness, "rc (" ++ text ++ ")")
  | (``Code.cases, #[_, cases]) =>
      let cases ← Body.kernelWhnf cases
      let #[_, _, _, _, alternatives] := cases.getAppArgs | return none
      let alternatives ← Body.listElements (← mkAppM ``Array.toList #[alternatives])
      let mut arms := #[]
      let mut texts := #[]
      for alternative in alternatives do
        let (witness, holes) ←
          (Body.search search (← mkAppM ``Alt.getCode #[alternative])).run #[]
        unless holes.isEmpty do return none
        arms := arms.push (mkApp (mkConst ``ShapedWitness.body) (← Body.witnessExpr witness))
        texts := texts.push ("body (" ++ Body.witnessFormat witness ++ ")")
      return some (mkApp (mkConst ``ShapedWitness.objectTag)
          (← mkListLit (mkConst ``ShapedWitness) arms.toList),
        "objectTag [" ++ Format.joinSep texts.toList ", " ++ "]")
  | _ => return none

/-- The shaped route for `f` (see the module documentation): `some` with the theorems it adds, or
`none`, with the environment restored, when it does not take the body. -/
def certify? (hooks : Module.Hooks) (context : Context) : TermElabM (Option Outcome) := do
  let env ← getEnv
  try
    let ns := context.ns?.getD (context.f ++ `codegen)
    let inputE := context.inputE
    let inlineName := ns ++ `inline_closure
    let inlineType ← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) inputE)
      (mkConst ``Bool.true)
    let inline ← hooks.addTheorem inlineName inlineType
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      s!"The input `{ns ++ `input}` of `{context.f}` is evaluated with the inline-closure \
        header (`Config.lp64InlineClosure`)."
    let shapesName := ns ++ `shapes
    let shapeType := mkConst ``ObjectShape
    let layoutsE ← mkListLit (mkConst ``ConstructorLayout)
      (context.candidate.constructors.map fun info =>
        mkApp4 (mkConst ``ConstructorLayout.mk) (mkNatLit info.cidx) (mkNatLit info.size)
          (mkNatLit info.usize) (mkNatLit info.ssize))
    let shapesValue ← withLocalDeclD `localId (mkConst ``FVarId) fun localId => do
      let test ← mkAppM ``BEq.beq
        #[localId, mkApp (mkConst ``FVarId.mk) (toExpr context.candidate.discriminant.name)]
      mkLambdaFVars #[localId] (← mkAppM ``cond
        #[test, ← mkAppM ``Option.some #[mkApp (mkConst ``ObjectShape.constructor) layoutsE],
          mkApp (mkConst ``Option.none [.zero]) shapeType])
    let constructorNames := context.candidate.constructors.map (·.name)
    let source := match context.candidate.defaultType? with
      | some typeName => s!"the inductive type `{typeName}` of the `cases`, whose alternatives \
          are constructor alternatives and a default alternative"
      | none => "its alternatives"
    hooks.addDefinition shapesName (mkConst ``ShapeContext) shapesValue
      s!"The shape context of the shaped route for `{context.f}`: the parameter \
        `{context.candidate.discriminant.name}` of the object `cases` of `{ns ++ `code}` has the \
        constructor shape with the layouts of the constructors {constructorNames} of \
        {source} (`ObjectShape.constructor`); no other local has a shape."
    let mut coverage := #[]
    if let some typeName := context.candidate.defaultType? then
      let discriminantE := mkApp (mkConst ``FVarId.mk) (toExpr context.candidate.discriminant.name)
      let claimE ← mkEq (mkApp (mkConst shapesName) discriminantE)
        (← mkAppM ``Option.some #[mkApp (mkConst ``ObjectShape.constructor) layoutsE])
      let tagsE ← mkAppM ``List.map #[mkConst ``ConstructorLayout.tag, layoutsE]
      let ctorIdxInfo ← getConstInfo (typeName ++ `ctorIdx)
      let ctorIdxE := mkConst ctorIdxInfo.name (ctorIdxInfo.levelParams.map fun _ => Level.zero)
      let coverE ← forallTelescopeReducing (← inferType ctorIdxE) fun binders _ => do
        mkForallFVars binders (← mkAppM ``Membership.mem #[tagsE, mkAppN ctorIdxE binders])
      let statement ← mkAppM ``And #[claimE, coverE]
      let proof ← Term.withoutErrToSorry do
        let proof ← Term.elabTermEnsuringType (← `(by
          refine ⟨rfl, ?_⟩
          intros
          rename_i value
          cases value <;> exact List.mem_of_elem_eq_true rfl)) (some statement)
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars proof
      if proof.hasSorry || proof.hasMVar then
        throwError "shaped: no proof that the layouts cover the constructors of {typeName}"
      let coverageName := ns ++ `shapes_constructors
      let heartbeats ← hooks.addTheorem coverageName statement proof
        s!"The shape context `{shapesName}` claims the layouts of all the constructors \
          {constructorNames} of `{typeName}` for the parameter \
          `{context.candidate.discriminant.name}`, and the tag `{typeName}.ctorIdx` of every \
          value of `{typeName}`, with its universe parameters at 0, is the tag of one of them: the \
          default alternative of the `cases` of `{ns ++ `code}` is taken exactly for the \
          constructors of `{typeName}` other than those of its constructor alternatives."
      coverage := coverage.push (coverageName, heartbeats)
    let readyE := mkConst context.readyName
    -- The generated callee of the input over the program and runtime interface of the closing
    -- theorem `partialE`, and its base context, declaration, body and lowering, by `rfl`.
    let withCallee (partialE : Expr) : MetaM Expr := do
      let .forallE _ calleeType _ _ ← whnfR (← inferType partialE)
        | throwError "shaped: the closing theorem takes no callee"
      let #[programE, runtimeE] := calleeType.getAppArgs
        | throwError "shaped: unexpected callee type {calleeType}"
      let mut partialE :=
        mkApp partialE (← Module.generatedCalleeE context.line inputE readyE programE runtimeE)
      for _ in [0:4] do
        let .forallE _ equation _ _ ← whnfR (← inferType partialE)
          | throwError "shaped: the closing theorem has no equation"
        let some (_, _, right) := equation.eq?
          | throwError "shaped: unexpected premise {equation}"
        partialE := mkApp partialE (← mkEqRefl right)
      return partialE
    let (refinesConst, partialE, targetNames, memberTheorems, moduleText) ←
      match context.module? with
      | none =>
        match context.links?, context.candidate.headerCalls with
        | some (linksE, linkedE), true =>
          -- The call table of the header targets over the lookup of the links, at the generated
          -- callee of the input (`Closing.Input.shapedCallRefines_of_validateShaped_linked`),
          -- whose declaration is not an extern (`CalleeEntryReady.notExtern`).
          let refinesConst := ``Closing.Input.shapedCallRefines_of_validateShaped_linked
          let entryConst := if context.line then
              ``Closing.Input.LineCalleeReady.toCalleeEntryReady
            else ``Closing.Input.CalleeReady.toCalleeEntryReady
          let entryE ← mkAppM entryConst #[readyE]
          let notExternE ← mkAppM ``Closing.Input.CalleeEntryReady.notExtern #[entryE]
          let partialE := mkAppN (mkConst refinesConst)
            #[inputE, mkConst inlineName, mkConst shapesName, notExternE, linksE, linkedE]
          let .forallE _ tableType _ _ ← whnfR (← inferType partialE)
            | throwError "shaped: {refinesConst} takes no call table"
          let #[programE, functionsE] := tableType.getAppArgs
            | throwError "shaped: unexpected call table type {tableType}"
          let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
            #[none, none, none, none, none, none, none, none,
              mkApp (mkConst ``Closing.Input.programCertificate) inputE]
          let tableE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
            (← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
              (context.headerTargets programE functionsE namesNodupE))
          pure (refinesConst, ← withCallee (mkApp partialE tableE), context.headerNames, #[],
            s!"`[{ns ++ `declaration}]` with the functions of `lean.h` it calls")
        | _, _ =>
          let refinesConst := ``Closing.Input.shapedCallRefines_of_validateShaped
          pure (refinesConst, ← withCallee
              (mkAppN (mkConst refinesConst) #[inputE, mkConst inlineName, mkConst shapesName]),
            #[], #[], s!"`[{ns ++ `declaration}]`")
      | some shapedMembers =>
        let members ← shapedMembers inputE (mkConst inlineName)
        let partialE ←
          withCallee (mkApp2 members.refines (mkConst shapesName) members.table)
        pure (``Closing.Input.shapedModuleCallRefines_of_validateShaped, partialE,
          members.targetNames, members.theorems,
          s!"the declarations of the callees `{ns ++ `callee}`s of `{context.f}`")
    let partialType ← whnfR (← inferType partialE)
    -- The arguments of `BodyModule.validateShaped` in the premise of `refinesConst`.
    let arguments ← forallBoundedTelescope partialType (some 2) fun binders _ => do
      let #[_, checked] := binders | throwError "shaped: {refinesConst} has no premise"
      let some (_, lhs, _) := (← instantiateMVars (← inferType checked)).eq?
        | throwError "shaped: the premise of {refinesConst} is not an equation"
      pure lhs.getAppArgs
    let count := arguments.size
    unless count ≥ 9 do throwError "shaped: the premise of {refinesConst} has {count} arguments"
    let search : Body.SearchContext :=
      { profile := arguments[count - 9]!, module := arguments[count - 8]!,
        P := arguments[count - 5]!, callee := arguments[count - 3]!, targetNames,
        checkNodes := false }
    let checkName := ns ++ `shaped_check
    let attempt (checkNodes : Bool) : TermElabM (Option (Expr × Format × Nat)) := do
      let some (witnessE, text) ← shapedWitness { search with checkNodes } context.codeE
        | return none
      let .forallE _ checkedType _ _ ← whnfR (← Meta.instantiateForall partialType #[witnessE])
        | return none
      let saved ← getEnv
      try
        let heartbeats ← hooks.addTheorem checkName checkedType
          (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
          s!"The body `{ns ++ `code}` of `{context.f}` passes the shaped validator on the \
            witness `{text}`: one kernel evaluation of `BodyModule.validateShaped` to `true` \
            for the profile `BodyProfile.header` at the arities of {moduleText}, the call \
            table of its functions, the object-tag layer `ObjectTagLayer.header`, the shape \
            context `{shapesName}`, no shaped calls and the generated callee of \
            `{context.readyName}`."
        return some (witnessE, text, heartbeats)
      catch _ =>
        setEnv saved
        return none
    let unchecked ← attempt false
    let some (witnessE, text, check) ← if unchecked.isSome then pure unchecked else attempt true
      | return none
    let refinesValue := mkAppN partialE #[witnessE, mkConst checkName]
    let refinesType ← instantiateMVars (← inferType refinesValue)
    let fn := refinesType.getAppFn
    let refinesArguments := refinesType.getAppArgs
    let size := refinesArguments.size
    unless (fn.isConstOf ``ShapedCallRefines && size == 8) ||
        (fn.isConstOf ``ShapedModuleCallRefines && size == 9) do
      throwError "shaped: {refinesConst} does not conclude ShapedCallRefines"
    let refinesType := mkAppN fn
      ((refinesArguments.set! (size - 3) context.functionE).set! (size - 2) context.declarationE
        |>.set! (size - 1) context.codeE)
    let refines ← hooks.addTheorem context.refinesName refinesType refinesValue
      s!"The Clight function `{ns ++ `function}` refines the impure LCNF body \
        `{ns ++ `code}` of the declaration `{ns ++ `declaration}` of `{context.f}` in the model \
        of the closed calls of {moduleText} over the top-half primitives, over the \
        program of its C file checked against the inline-closure header and the data runtime \
        layers over `EndToEnd.dispatcherBase` (`{if size == 8 then "ShapedCallRefines" else "ShapedModuleCallRefines"}`, \
        claim level 1 with the \
        premises {premises shapesName}): every terminating run of the body from arguments of \
        the parameter types with those shapes, in a heap below its frontier, is a \
        `ClightCallRun` of the function whose result has the generated type of the \
        declaration's result type (`{refinesConst}` on `{checkName}`)."
    return some
      { shapesName, witness := toString text
        theorems := #[(inlineName, inline)] ++ coverage ++ memberTheorems ++
          #[(checkName, check), (context.refinesName, refines)] }
  catch _ =>
    setEnv env
    return none

end LeanCodegen.Tactic.Codegen.Shaped
