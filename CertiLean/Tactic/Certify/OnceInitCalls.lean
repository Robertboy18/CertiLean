/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.OnceCold
import CertiLean.Tactic.Certify.CallRoute
import CertiLean.Tactic.Certify.Once

/-!
# The initializer of a once cell on the call route

A once cell stores the value of a closed term `c` that the compiler extracts
(`Lean.Compiler.LCNF.extractClosed`): a declaration of the mono phase with no parameter and no
kernel constant. Its C definition in the evaluation is the initializer of the cell, which the
emitter names by the `initName` of `c`. The premise `OnceInitRefines program initFunction value`
of the cold claims (`OnceColdCallRefines`, `OnceInitialRefines`) is about that initializer.

* `Once.closedMeaning?`: the Lean meaning of `c`, the term of its mono code (`Code.toExpr`) with
  its `let`s substituted and each call of an auxiliary `g._redArg` of reduced arity replaced by the
  Lean function of its node on the call route (`Once.reducedApplications?`), when it checks. The
  binder types of the mono phase are not those of the source (a `Char` is a `UInt32` there), so
  the term keeps no binder.
* `Once.initializerComputes`: the call route (`callsTotalOf`) on the initializer at that meaning,
  under the names `scope.certified.*` of a name `scope` of the reader (`f.certified.init._closed_0`
  for the closed term `f._closed_0` of a reader `f`): the theorem `scope.certified.computes`, that
  the initializer computes the Clight value of the scalar of the meaning from no argument, and
  `scope.certified.total`. A meaning that is a small non-negative `Int` (`Once.taggedIntLiteral?`)
  goes to the call route at its tagged word.
* `OnceInitRefines.of_computes_scalar`, `OnceInitRefines.of_computes_tagged` and
  `Once.initRefinesProof`: the premise `OnceInitRefines` of the initializer at the stored value
  `.scalar s`, for the scalar `s` of the meaning, or `.tagged p`, for an initializer that returns
  `lean_box(p)`, from `scope.certified.computes` at the dispatcher of the program of the reader.
* `Once.closedInitRefines`: the stored value of a closed term and the premise `OnceInitRefines` of
  its initializer, by the three steps above.
* `Once.addInitialClosedClaim`: certify's claim `f.certified.refines_initial_closed`, the claim
  `f.certified.refines_initial` from the initial memory of the program with every premise
  discharged by the three steps above at each closed term that the body of `f` reads.
* `BodyProfile.headerFree`, `BodyProfile.inlineHeader` and `Once.profileInline`: at an input
  evaluated with the inline-closure header, the once route validates the body under the facts of
  its profile that state nothing of a header and the header certificates of that header, at the
  header of the input's certificate; the initializers of its cells then go to the call route at
  that header.

These hold for every closed term whose meaning checks and whose initializer the call route
takes, at every program; the pinned tests are examples.
-/

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- **The premise `OnceInitRefines` of an initializer that computes a scalar.** An initializer
`initFunction` without parameters that computes, at the dispatcher of `program`, the Clight
value `scalarValue scalar` of a scalar from no argument meets `OnceInitRefines program
initFunction (.scalar scalar)`: `OnceInitRefines.of_computes`, where every world relates the
scalar to its Clight value (`valueRelation_scalarValue`). -/
theorem OnceInitRefines.of_computes_scalar {program : CheckedProgram}
    {initFunction : Clight.Function} {scalar : CertiLean.Runtime.Scalar}
    (parameters : initFunction.parameters = [])
    (computes :
      CertiLean.Runtime.Header.Inline.Computes program (dispatcher program) initFunction []
        (scalarValue scalar)) :
    OnceInitRefines program initFunction (.scalar scalar) :=
  .of_computes parameters computes fun _ => ⟨valueRelation_scalarValue _ scalar, trivial⟩

/-- **The premise `OnceInitRefines` of an initializer that computes a tagged scalar.** An
initializer `initFunction` without parameters that computes, at the dispatcher of `program`, the
tagged word `taggedWord payload` of `lean_box(payload)` from no argument, with `payload` below the
small-number bound of the 64-bit runtime, meets `OnceInitRefines program initFunction (.tagged
payload)`: `OnceInitRefines.of_computes`, where every world relates the tagged scalar to its word
(`ValueRelation.tagged`). -/
theorem OnceInitRefines.of_computes_tagged {program : CheckedProgram}
    {initFunction : Clight.Function} {payload : Nat}
    (fits : payload < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (parameters : initFunction.parameters = [])
    (computes :
      CertiLean.Runtime.Header.Inline.Computes program (dispatcher program) initFunction []
        (.long (taggedWord payload))) :
    OnceInitRefines program initFunction (.tagged payload) :=
  .of_computes parameters computes fun _ => ⟨.tagged payload fits, trivial⟩

end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws

/-- The facts of `profile` that state nothing of its runtime header, at the header `header`: the
literal, boxing, byte-order, runtime-layer, projection-identifier, program, composite,
extern-call, decrement, partial-application, `Array`-table, `Nat`-call, row-result and
exact-call facts of `profile`, and no header certificate (`boxHeader`, `literalHeader`,
`scalarBoxHeader`, `setterHeader`, `unreachableHeader`, `setTagHeader`, `decrementHeader`), no
scalar setters, no reference counts, no closures, no release facts and no exclusivity chain.
This holds for every program, runtime, projection identifiers, pair of headers and primitives. -/
def BodyProfile.headerFree {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : Runtime.Primitives}
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (header : Program.HeaderBoundary) :
    BodyProfile program runtime projectionIds header primitives where
  literal := profile.literal
  boxing := profile.boxing
  littleEndian := profile.littleEndian
  scalarBoxingLayer := profile.scalarBoxingLayer
  constructorLayer := profile.constructorLayer
  projectionHeader := profile.projectionHeader
  emittedProgram := profile.emittedProgram
  composites := profile.composites
  externCalls := profile.externCalls
  decrement := profile.decrement
  setterLayer := profile.setterLayer
  partialApplications := profile.partialApplications
  arrayCallees := profile.arrayCallees
  natCalls := profile.natCalls
  rowResults := profile.rowResults
  exactCalls := profile.exactCalls
  byteArrayCalls := profile.byteArrayCalls

/-- The facts of `profile` that state nothing of a header (`BodyProfile.headerFree`), at the header
of the input `input` evaluated with the inline-closure header (`inline`), with the header
certificates of that header that `BodyProfile.headerContractAt` gives as well: those of
`lean_box`, `lean_unsigned_to_nat`, the object setters and constructor allocation, the scalar
boxes and `lean_internal_panic_unreachable`. This holds for every program, runtime, projection
identifiers, header and primitives of `profile`. -/
noncomputable def BodyProfile.inlineHeader {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : Runtime.Primitives}
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (input : EndToEnd.Closing.Input) (inline : input.inlineClosure = true) :
    BodyProfile program runtime projectionIds input.header primitives :=
  { profile.headerFree input.header with
    boxHeader :=
      some ⟨GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _
        (input.inlineHeader_build_eq inline)⟩
    literalHeader :=
      some ⟨GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build _ _ _
        (input.inlineHeader_build_eq inline)⟩
    setterHeader :=
      some ⟨by
        obtain ⟨ids, initialization⟩ :=
          GeneratedMain.InlineRuntimeHeaderClight.initializationBoundaryCertificate_of_build _ _ _
            (input.inlineHeader_build_eq inline)
        exact ⟨{ ids, initialization }⟩⟩
    scalarBoxHeader :=
      some ⟨fun type =>
        GeneratedMain.InlineRuntimeHeaderClight.scalarBoxCertificate_of_build _ _ _ type
          (input.inlineHeader_build_eq inline)⟩
    unreachableHeader :=
      some ⟨GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
        (UnreachableHeaderClight.spec _)
        (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs
          (UnreachableHeaderClight.spec_mem_externalSpecs _) (by decide))
        (input.inlineHeader_build_eq inline)⟩ }

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Tactic.Certify

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd

/-- The term `e` with every `let` replaced by its value, outermost first (the mono code of a
closed term, `Code.toExpr`, is a chain of `let`s). -/
partial def Once.substituteLets : Expr → Expr
  | .letE _ _ value body _ => Once.substituteLets (body.instantiate1 value)
  | e => e

/-- The term `e` with each application `g._redArg a ...` of an auxiliary of reduced arity
(`Compiler.LCNF.Decl.reduceArity`, which drops the parameters of `g` that its body does not use),
which is no declaration and whose C definition is a definition of `evaluation`, replaced by the
application of the Lean function of its node on the call route
(`Calls.reducedAuxiliarySignature?`, `g` at the kept parameters and at `default` at the dropped
ones) to the arguments that are not erased (`lcErased`, the argument of the parameter
`_dummy : lcVoid` of an auxiliary that keeps no parameter); or why there is none: such an
auxiliary has no C definition or no such Lean function. -/
def Once.reducedApplications? (evaluation : Evaluation) (e : Expr) :
    MetaM (Except String Expr) := do
  let env ← getEnv
  let missing ← IO.mkRef (none : Option String)
  -- Each application is replaced as a whole, before its head and its arguments are visited.
  let result ← Meta.transform e (pre := fun e => do
    let .const declName _ := e.getAppFn | return .continue
    unless declName matches .str _ "_redArg" do return .continue
    if env.contains declName then return .continue
    let some definition := evaluation.definitions.find? (·.declaration.name == declName)
      | missing.set (some s!"{declName} has no C definition"); return .done e
    match ← Calls.reducedAuxiliarySignature? declName definition.declaration.params.toList with
    | .ok root =>
      let arguments := e.getAppArgs.filter (!·.isConstOf ``lcErased)
      return .visit (mkAppN root.lean arguments).headBeta
    | .error reason => missing.set (some reason); return .done e)
  match ← missing.get with
  | some reason => return .error reason
  | none => return .ok result

/-- The Lean meaning of the closed term `c`: the term of its mono code (`getMonoDecl?`,
`Code.toExpr`) with its `let`s substituted (`Once.substituteLets`), each constant of `known`
replaced by its meaning there (the closed terms that `c` reads, whose constants exist in the
compiler's environment only), and its calls of auxiliaries of reduced arity replaced
(`Once.reducedApplications?` over `evaluation`), when `c` has no parameter and no universe
parameter and the term has no free variable and checks (`Meta.check`); or why there is none, such
as for a code that branches or binds a local function. -/
def Once.closedMeaning? (evaluation : Evaluation) (c : Name) (known : List (Name × Expr) := []) :
    MetaM (Except String Expr) := do
  let some decl ← getMonoDecl? c | return .error s!"{c} has no mono declaration"
  unless decl.params.isEmpty && decl.levelParams.isEmpty do
    return .error s!"{c} has parameters"
  let .code code := decl.value | return .error s!"{c} has no code"
  let substituted := (Once.substituteLets code.toExpr).replace fun e => match e with
    | .const name _ => known.lookup name
    | _ => none
  let meaning ← match ← Once.reducedApplications? evaluation substituted with
    | .ok meaning => pure meaning
    | .error reason => return .error reason
  if meaning.hasLooseBVars || meaning.hasFVar || meaning.hasMVar then
    return .error s!"the code of {c} binds a variable"
  try
    check meaning
    return .ok meaning
  catch e => return .error s!"the term of {c} does not check: {← e.toMessageData.toString}"

/-- The payload `n` of the meaning `lean` of a closed term when it is the `Int` literal `n` or
`Int.ofNat m` where `m` reduces (`whnf`) to the literal `n`, with `n < 2 ^ 31`: the `Int` whose
object is the tagged scalar `lean_box(n)` on a 64-bit target; `none` otherwise. -/
def Once.taggedIntLiteral? (lean : Expr) : MetaM (Option Nat) := do
  let n? ← if lean.isAppOfArity ``OfNat.ofNat 3 && lean.appFn!.appFn!.appArg!.isConstOf ``Int then
      pure lean.appFn!.appArg!.rawNatLit?
    else if lean.isAppOfArity ``Int.ofNat 1 then
      match ← whnf lean.appArg! with
      | .lit (.natVal n) => pure (some n)
      | _ => pure none
    else pure none
  return n?.filter (· < 2 ^ 31)

/-- For the closed term `c` with the Lean meaning `lean` (`Once.closedMeaning?`), whose C
definition, the initializer of its once cell, is the definition `index` of `evaluation` (the
evaluation `evaluationE` of the recording `recordE` under the configuration `configName`, with the
facts `validE` and the checks `checksE`), under the names `scope.certified.*`: the input
`scope.certified.input`, the program `scope.certified.program` and the function
`scope.certified.function` of the initializer, then the theorems of the call route at the root
signature of `lean` (`callsTotalOf`), the names of which it returns: `scope.certified.computes`,
that the initializer computes the Clight value of the scalar of `lean` from no argument, the
theorems of its callees and `scope.certified.total`. When `lean` is a small non-negative `Int`
`n` (`Once.taggedIntLiteral?`), the meaning is its tagged word `taggedWord n` instead, a `UInt64`:
`computes` then says that the initializer returns the tagged scalar object `lean_box(n)`. Rejects
(`fail`) when `lean` has no scalar signature or the call route does not take the initializer.
With `contracts`, the call route takes the contract node of `lean_nat_to_int` under the LP64
header and the inline-closure header (`callsTotalOf` with `contracts`): the theorems then hold at every runtime interface with
the contracts and the adapted `lean_is_scalar`, and the route rejects after `computes`. -/
def Once.initializerComputes (spent : IO.Ref (Nat × Array StepCost)) (c scope configName : Name)
    (evaluation : Evaluation) (index : Nat) (recordE evaluationE validE checksE lean : Expr)
    (fail : {α : Type} → String → DecisionM α) (contracts : Bool := false) :
    DecisionM (Array Name) := do
  let lean ← match ← Once.taggedIntLiteral? lean with
    | some n => pure (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.taggedWord) (mkNatLit n))
    | none => pure lean
  let signature ← match ← parameterSignatureOf? lean (← inferType lean) [] with
    | .ok signature => pure signature
    | .error reason => fail s!"the closed term {c}: {reason}"
  let signature ← match ← signature.scalarSignature? with
    | .ok signature => pure signature
    | .error reason => fail s!"the closed term {c}: {reason}"
  let ns := scope ++ `certified
  let inputE := mkConst (ns ++ `input)
  addDefinition (ns ++ `input) (mkConst ``Closing.Input)
    (← callsInputOf recordE evaluationE validE checksE index
      (configName == ``Config.lp64InlineClosure))
    s!"The C definition of the closed term `{c}`, the initializer of its once cell: the input \
      of the call route."
  let program := mkApp (mkConst ``Closing.Input.program) inputE
  let function := mkApp (mkConst ``Closing.Input.function) inputE
  addDefinition (ns ++ `program) (← inferType program) program
    s!"The CompCert program of `{ns ++ `input}`, with the checked composite environment of the \
      header of `{configName}`."
  addDefinition (ns ++ `function) (← inferType function) function
    s!"The Clight function of the initializer of the once cell of `{c}`."
  let (names, _, _, _) ← callsTotalOf spent scope configName evaluation index recordE evaluationE
    validE checksE fail none (some { signature, lean, erased := #[], slots := [] })
    (contracts := contracts)
  return names

/-- The stored value and the proof of `OnceInitRefines program function value` from the theorem
`computes` of `Once.initializerComputes`, that the initializer `function` of a closed term
computes the Clight value `scalarValue s` of the scalar `s` of its meaning from no argument:
`OnceInitRefines.of_computes_scalar` at the dispatcher of `program`, the program of the reader of
the once cell (that of the initializer up to unfolding), with the stored value `.scalar s`; or
the tagged word of `lean_box(p)` (`Calls.taggedNat?`) with `p` below the small-number bound of the
64-bit runtime (by `decide`): `OnceInitRefines.of_computes_tagged`, with the stored value
`.tagged p`. The proof is checked (`Meta.check`). -/
def Once.initRefinesProof (program function : Expr) (computes : Name) : MetaM (Expr × Expr) := do
  let dispatcherE := mkApp (mkConst ``EndToEnd.dispatcher) program
  let unitE := mkConst ``Unit.unit
  let mut applied := mkConst computes
  let mut statement ← inferType applied
  if let .forallE _ runtime body _ := statement then
    if runtime.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.Interface then
      applied := mkApp applied dispatcherE
      statement := body.instantiate1 dispatcherE
  if let .forallE _ unit body _ := statement then
    if unit.isConstOf ``Unit then
      applied := mkApp applied unitE
      statement := body.instantiate1 unitE
  let returned := statement.getAppArgs.back?.getD unitE
  let parameters ← mkEqRefl
    (mkApp (mkConst ``CertiLean.CompCert.V318.Clight.Function.parameters) function)
  -- The tagged scalar object `lean_box(p)` of a payload below the bound of a small `Nat`.
  if statement.isAppOf ``CertiLean.Runtime.Header.Inline.Computes then
    if let some payload := Calls.taggedNat? returned then
      let fits ← mkDecideProof (← mkAppM ``LT.lt #[payload,
        mkApp (mkConst ``CertiLean.Runtime.smallNatBound)
          (mkConst ``CertiLean.RuntimeLimits.lean64)])
      let proof := mkAppN (mkConst ``OnceInitRefines.of_computes_tagged)
        #[program, function, payload, fits, parameters, applied]
      check proof
      return (mkApp (mkConst ``CertiLean.Runtime.Value.tagged) payload, proof)
  unless statement.isAppOf ``CertiLean.Runtime.Header.Inline.Computes &&
      returned.isAppOfArity ``scalarValue 1 do
    throwError "{computes} does not compute the Clight value of a scalar:{indentExpr statement}"
  let scalar := returned.appArg!
  let proof := mkAppN (mkConst ``OnceInitRefines.of_computes_scalar)
    #[program, function, scalar, parameters, applied]
  check proof
  return (mkApp (mkConst ``CertiLean.Runtime.Value.scalar) scalar, proof)


/-- The value map `fun n => bif n == c₁ then v₁ else … else vₖ` of the closed terms `cᵢ` with the
stored values `vᵢ` (the last value at every other name), and none when there is no entry. -/
def Once.valueMap (entries : List (Name × Expr)) : MetaM (Option Expr) := do
  let some (_, last) := entries.getLast? | return none
  withLocalDeclD `n (mkConst ``Name) fun n => do
    let mut body := last
    for (c, value) in entries.reverse.drop 1 do
      body := mkApp4 (mkConst ``cond [Level.one]) (mkConst ``CertiLean.Runtime.Value)
        (← mkAppM ``BEq.beq #[n, toExpr c]) value body
    return some (← mkLambdaFVars #[n] body)

/-- The stored value of the closed term `c`, the initializer of its once cell and the proof of
`OnceInitRefines` of that initializer at the program `programE`: its Lean meaning
(`Once.closedMeaning?`), the theorems of the call route on its initializer, the definition of `c`
in `evaluation`, under the names `base.<c>.certified.*` at the last component `<c>` of `c`
(`Once.initializerComputes`, at the record `recordE`, the evaluation `evaluationE`, the facts
`validE` and the checks `checksE` of the reader), the initializer `base.<c>.certified.function` and
`Once.initRefinesProof`. An error when `c` has no meaning, its initializer no definition or the
call route rejects it. -/
def Once.closedInitRefines (spent : IO.Ref (Nat × Array StepCost)) (configName : Name)
    (evaluation : Evaluation) (recordE evaluationE validE checksE : Expr) (base : Name)
    (programE : Expr) (c : Name) : Elab.Term.TermElabM (Expr × Expr × Expr) := do
  let lean ← match ← Once.closedMeaning? evaluation c with
    | .ok lean => pure lean
    | .error reason => throwError "no Lean meaning of {c}: {reason}"
  let some index := evaluation.definitions.findIdx? (·.declaration.name == c)
    | throwError "no C definition of {c}"
  let fail {α : Type} (reason : String) : DecisionM α :=
    throwThe Rejection { phase := "once", reason }
  let scope := base ++ .mkSimple (c.componentsRev.head?.map toString |>.getD "")
  let result ← ExceptT.run (Once.initializerComputes spent c scope configName evaluation index
    recordE evaluationE validE checksE lean fail)
  let names ← match result with
    | .ok names => pure names
    | .error rejection => throwError "the call route rejects {c}: {rejection.reason}"
  let computes := scope ++ `certified ++ `computes
  unless names.contains computes do throwError "no {computes}"
  let functionE := mkConst (scope ++ `certified ++ `function)
  let (value, proof) ← Once.initRefinesProof programE functionE computes
  return (value, functionE, proof)

/-- The docstring of the claim `f.certified.refines_initial_closed` of the once route, of the
function `f`, whose body starts with the scalar once reads of the closed terms `names`. -/
def Once.refinesClosedDoc (ns f : Name) (names : List Name) : String :=
  s!"The claim `{ns ++ `refines_initial}` of `{f}` with no premise left: the Clight function \
    `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure LCNF body \
    `{ns ++ `code}` from the initial memory of the program, in which the once cells of the closed \
    terms {Once.namesText names} are cold or warm with every source cell empty \
    (`EndToEnd.OnceInitialRefines`, level 1 with no premise), at the value map of the stored \
    value of each closed term, the scalar of its Lean meaning. For each closed term `c`, its \
    initializer is the C definition `{ns ++ `init}.<c>.certified.function` of the evaluation, at the \
    last component `<c>` of `c`, which the call route certifies \
    (`{ns ++ `init}.<c>.certified.computes`, that it computes the Clight value of that scalar from \
    no argument), and `EndToEnd.OnceInitRefines.of_computes_scalar` gives the premise \
    `EndToEnd.OnceInitRefines` of it; the typing premise is `GeneratedValueType.scalar` and the \
    lookup of the initializer in the lowered definitions is checked by the kernel (`Eq.refl`)."

/-- The claim `ns.refines_initial_closed` of the once route: `ns.refines_initial` (the claim from
the initial memory of the program under the premises of each read, `Once.addInitialClaim`) at
the scalar once reads of the closed terms `reads` at the head of the body, in order, with every
premise discharged. For each closed term `c`: its Lean meaning (`Once.closedMeaning?`), the
theorems of the call route on its initializer, the definition of `c` in `evaluation`, under the
names `ns.init.<c>.certified.*` at the last component `<c>` of `c`
(`Once.initializerComputes`, at the record `recordE`, the evaluation `evaluationE`, the facts
`validE` and the checks `checksE` of the reader), and the proof of `OnceInitRefines` at the
program `ns.program` (`Once.initRefinesProof`) with the stored value `.scalar s`; then
`ns.refines_initial` at the value map of the stored values (`Once.valueMap`), the typing proofs
`GeneratedValueType.scalar s`, the initializers `ns.init.<c>.certified.function`, the proofs
`Eq.refl` of their lookups and those of `OnceInitRefines`. The kernel's cost of the claim, or the
zero cost, with the environment of before (no declaration of the attempt stays), when
`ns.refines_initial` does not exist, when a closed term has no meaning, its initializer no
definition or the call route rejects it, when half of the heartbeats are spent, or when an error,
a runtime one included, stops the attempt (the trace class `CertiLean.kernel` prints the
reason). The attempt runs with half of the heartbeats left. -/
def Once.addInitialClosedClaim (spent : IO.Ref (Nat × Array StepCost)) (configName : Name)
    (evaluation : Evaluation) (recordE evaluationE validE checksE : Expr) (ns f : Name)
    (reads : List Name) : Elab.Term.TermElabM KernelCost := do
  let env ← getEnv
  let some initial := env.find? (ns ++ `refines_initial) | return {}
  let context ← readThe Core.Context
  let now ← IO.getNumHeartbeats
  let used := now - context.initHeartbeats
  if context.maxHeartbeats != 0 && 2 * used > context.maxHeartbeats then return {}
  -- The attempt may spend at most half of the heartbeats left, so that a failed attempt leaves
  -- the rest of the certification its budget.
  let bounded (ctx : Core.Context) : Core.Context :=
    if ctx.maxHeartbeats == 0 then ctx
    else { ctx with initHeartbeats := now, maxHeartbeats := (ctx.maxHeartbeats - used) / 2 }
  let attempt : Elab.Term.TermElabM KernelCost := do
    let programE := mkConst (ns ++ `program)
    let mut entries : Array (Name × Expr × Expr × Expr) := #[]
    for c in reads do
      let (value, functionE, proof) ← Once.closedInitRefines spent configName evaluation recordE
        evaluationE validE checksE (ns ++ `init) programE c
      entries := entries.push (c, value, functionE, proof)
    let some valueE ← Once.valueMap (entries.toList.map fun (c, value, _) => (c, value))
      | throwError "no once read"
    let mut statement := initial.type
    let mut arguments := #[valueE]
    let .forallE _ _ body _ := statement | throwError "unexpected {ns ++ `refines_initial}"
    statement := body.instantiate1 valueE
    for (_, value, functionE, proof) in entries do
      let typed := mkApp
        (mkConst ``CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType.scalar)
        value.appArg!
      let .forallE _ _ body _ := statement | throwError "unexpected {ns ++ `refines_initial}"
      statement := body.instantiate1 typed
      let .forallE _ _ body _ := statement | throwError "unexpected {ns ++ `refines_initial}"
      statement := body.instantiate1 functionE
      let .forallE _ definedType body _ := statement
        | throwError "unexpected {ns ++ `refines_initial}"
      let defined ← mkEqRefl definedType.appArg!
      statement := body.instantiate1 defined
      let .forallE _ _ body _ := statement | throwError "unexpected {ns ++ `refines_initial}"
      statement := body.instantiate1 proof
      arguments := arguments ++ #[typed, functionE, defined, proof]
    addTheorem (ns ++ `refines_initial_closed) (← Core.betaReduce statement)
      (mkAppN (mkConst (ns ++ `refines_initial)) arguments) (Once.refinesClosedDoc ns f reads)
  tryCatchRuntimeEx (withTheReader Core.Context bounded attempt) fun e => do
    setEnv env
    trace[CertiLean.kernel] "no {ns ++ `refines_initial_closed}: {e.toMessageData}"
    return {}

/-- Whether the input `inputE` is evaluated with the inline-closure header
(`Closing.Input.inlineClosure`, which Lean's reduction decides). -/
def Once.inputInline (inputE : Expr) : MetaM Bool := do
  return (← whnfD (mkApp (mkConst ``Closing.Input.inlineClosure) inputE)).isConstOf ``Bool.true

/-- The profile `profileE` of a body of the once route, stated at the header of
`Config.lp64Facts` (or at that of a filtered input, `Module.profileAtInput`), at the header of the
program certificate of the input `inputE`: at an input evaluated with the inline-closure header
(`Once.inputInline`), the facts of `profileE` that state nothing of a header with the header
certificates of the inline-closure header (`BodyProfile.inlineHeader`) at
`Closing.Input.header inputE`; `profileE` itself otherwise. -/
def Once.profileInline (inputE profileE : Expr) : MetaM Expr := do
  unless ← Once.inputInline inputE do return profileE
  let inline ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
    (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) inputE) (mkConst ``Bool.true))
  mkAppM ``CompCert.V318.Concrete.Runtime.BodyProfile.inlineHeader #[profileE, inputE, inline]

/-- The sentence that the docstring of a theorem of a body of the once route ends with at an
input evaluated with the inline-closure header (`inline`, `Once.profileInline`); the empty string
otherwise. -/
def Once.inlineDoc (inline : Bool) : String :=
  if inline then
    " The input is evaluated with the inline-closure header, so the profile actually selected is \
      `BodyProfile.inlineHeader` around it at `Closing.Input.header`, its facts that state \
      nothing of a header with the header certificates of that header (`Once.profileInline`)."
  else ""

end CertiLean.Tactic.Certify
