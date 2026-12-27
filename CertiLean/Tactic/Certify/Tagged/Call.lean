/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Body.CoveredReadProfile
public import CertiLean.EndToEnd.Closing.Tagged.RunClosed
public import CertiLean.Tactic.Certify.RunCheck

/-!
# The tagged call route: a call of a member that begins with object `cases`

The route for a body `let y := g xs; next` whose call is of a member `g` of its module whose body
begins with object `cases` and reads ground statics, in the warm closed model of the module (the
model whose calls of the statics read their values and whose calls of the members run their
bodies):

* `BodyProfile.headerWarmClosed`: the profile `BodyProfile.headerWarm` at the warm closed model
  `(Source.Model.prims.withWarmCells stored).closeCallsAt globals P`, with the same facts (closing
  the calls changes only the calls).
* `StaticValues.storedWithCells_eq_none` and `StaticValues.unstored_of_names`: a name of neither
  table has no stored value, the premise `unstored` of `TaggedRunCallTarget.ofClosedCases` from a
  check of names.
* `TaggedCall.candidate` and `TaggedCall.certify?`: the route. The member's body passes the strict
  object-cases run check `BodyProfile.checkRunCases` and the caller's body passes
  `BodyProfile.checkRunTaggedCall` against its tagged run call target
  (`TaggedRunCallTarget.ofClosedCases`), each by one kernel evaluation, at the ground statics that
  either body reads; the claim is `TaggedStaticsCountedRefines` at every value of the statics, from
  `BodyProfile.checkRunTaggedCall_closedCases`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC

/-- The profile `BodyProfile.headerWarm` at the warm closed model of the declarations `P`
(`(Source.Model.prims.withWarmCells stored).closeCallsAt globals P`): the same header
certificates, runtime layers and program facts, and the literal, box and decrement steps of
`Source.Model.prims`, which neither the warm reads nor closing the calls change. -/
noncomputable def BodyProfile.headerWarmClosed
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header)
    (globals : GlobalInfo) (stored : Name → Option CertiLean.Runtime.Value)
    (P : List (Decl .impure)) :
    BodyProfile (certified.lp64_headerCheckedProgram imports headerBuilt)
      (DataRuntime EndToEnd.dispatcherBase (certified.lp64_headerCheckedProgram imports headerBuilt)
        Program.GeneratedMainInlineHeader.identifiers.projection)
      Program.GeneratedMainInlineHeader.identifiers.projection header
      ((Source.Model.prims.withWarmCells stored).closeCallsAt globals P) where
  literal := (BodyProfile.headerWarm certified imports headerBuilt globals stored).literal
  boxing :=
    some ⟨{ box := fun _ _ _ _ _ evaluation => evaluation
            unbox := fun _ _ _ _ _ evaluation => evaluation }⟩
  littleEndian := (BodyProfile.headerWarm certified imports headerBuilt globals stored).littleEndian
  boxHeader := (BodyProfile.headerWarm certified imports headerBuilt globals stored).boxHeader
  literalHeader :=
    (BodyProfile.headerWarm certified imports headerBuilt globals stored).literalHeader
  setterHeader := (BodyProfile.headerWarm certified imports headerBuilt globals stored).setterHeader
  scalarBoxHeader :=
    (BodyProfile.headerWarm certified imports headerBuilt globals stored).scalarBoxHeader
  unreachableHeader :=
    (BodyProfile.headerWarm certified imports headerBuilt globals stored).unreachableHeader
  scalarBoxingLayer :=
    (BodyProfile.headerWarm certified imports headerBuilt globals stored).scalarBoxingLayer
  constructorLayer :=
    (BodyProfile.headerWarm certified imports headerBuilt globals stored).constructorLayer
  setterLayer := (BodyProfile.headerWarm certified imports headerBuilt globals stored).setterLayer
  projectionHeader :=
    (BodyProfile.headerWarm certified imports headerBuilt globals stored).projectionHeader
  emittedProgram :=
    (BodyProfile.headerWarm certified imports headerBuilt globals stored).emittedProgram
  composites := (BodyProfile.headerWarm certified imports headerBuilt globals stored).composites
  decrement :=
    some ⟨⟨Source.Model.prims_decrementRefinement.decrement,
      Source.Model.prims_decrementRefinement.delete⟩⟩
  counts := (BodyProfile.headerWarm certified imports headerBuilt globals stored).counts
  setters := (BodyProfile.headerWarm certified imports headerBuilt globals stored).setters

/-- A name of neither table has no stored value. -/
theorem StaticValues.storedWithCells_eq_none {statics : StaticValues} {cells : OnceStatics}
    {name : Name} (notStatic : name ∉ statics.pointers.map Prod.fst)
    (notCell : name ∉ cells.cells.map Prod.fst) :
    statics.storedWithCells cells name = none := by
  cases found : statics.storedWithCells cells name with
  | none => rfl
  | some _ =>
    rcases StaticValues.exists_mem_of_storedWithCells (by rw [found]; rfl) with
      ⟨_, member⟩ | ⟨_, _, member⟩
    · exact absurd (List.mem_map.mpr ⟨_, member, rfl⟩) notStatic
    · exact absurd (List.mem_map.mpr ⟨_, member, rfl⟩) notCell

/-- The declarations of `P` whose names are in neither table have no stored value: the premise
`unstored` of `TaggedRunCallTarget.ofClosedCases` from a decidable check of names. -/
theorem StaticValues.unstored_of_names {statics : StaticValues} {cells : OnceStatics}
    {P : List (Decl .impure)}
    (names :
      ∀ declaration ∈ P,
        declaration.name ∉ statics.pointers.map Prod.fst ∧
          declaration.name ∉ cells.cells.map Prod.fst) :
    ∀ declaration ∈ P, statics.storedWithCells cells declaration.name = none :=
  fun declaration member =>
    StaticValues.storedWithCells_eq_none (names declaration member).1 (names declaration member).2

end CertiLean.CompCert.V318.Concrete.Runtime

end

public meta section

namespace CertiLean.Tactic.Certify.TaggedCall

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Tactic.Certify.RunCheck

/-- The call site of a body `let y := g xs; next` of the definition `index` of `evaluation` whose
call, with arguments, is of another member `g` of its module (`Module.members?`) whose body begins
with object `cases`: the name of `g`, its body and `next`. -/
def site? (evaluation : Evaluation) (index : Nat) (code : Code .impure) :
    Option (Name × Code .impure × Code .impure) := do
  let .let declaration rest := code | none
  let .fap name arguments := declaration.value | none
  guard !arguments.isEmpty
  let members ← Module.members? evaluation index
  let definition ← members.tail.findSome? fun j =>
    (evaluation.definitions[j]?).filter (·.declaration.name == name)
  let .code calleeCode := definition.declaration.value | none
  guard (calleeCode matches .cases ..)
  pure (name, calleeCode, rest)

/-- The ground statics that the caller's body `code` and the member's body `calleeCode` read
(`Statics.staticReads`), each once. -/
def tables (functions : EmitC.Resolve.FunctionTable) (code calleeCode : Code .impure) :
    Array (Name × String) :=
  Statics.staticReads functions calleeCode (Statics.staticReads functions code)

/-- The witnesses and headrooms of the route at the call site `site?`: the member's body from the
headroom of the call to the headroom of `next`, and `next` from there to 0, at the statics
`tables` (`plan`), with no once reads and no other calls; none when `plan` takes either body
not. -/
def plans (functions : EmitC.Resolve.FunctionTable) (code calleeCode rest : Code .impure) :
    Option ((BodyWitness × Nat) × (BodyWitness × Nat)) := do
  let statics := (tables functions code calleeCode).map (·.1)
  let callee ← plan statics #[] #[] calleeCode
  let next ← plan statics #[] #[] rest
  pure (callee, next)

/-- Whether the route may take the definition `index` of `evaluation` with the body `code`: it has
a call site (`site?`) and `plan` takes both bodies (`plans`). -/
def candidate (evaluation : Evaluation) (index : Nat) (code : Code .impure) : Bool :=
  match site? evaluation index code with
  | some (_, calleeCode, rest) => (plans evaluation.functions code calleeCode rest).isSome
  | none => false

/-- The route for `f` (see the module documentation): `some` with the theorems it adds, or `none`,
with the environment restored, when the body has no call site (`site?`), `plan` does not take the
bodies, the body reads once cells, or the kernel rejects a check. The member `g` is added with the
other members of the module (`Module.addMembers`); the member's run check
`f.certified.callee.g.run_cases` and the caller's `f.certified.run_ready` hold at every value of the
statics, and so does the claim `f.certified.refines`. -/
def certify? (hooks : Module.Hooks) (context : RunCheck.Context) : TermElabM (Option Outcome) := do
  let some module := context.module? | return none
  unless context.reads.isEmpty do return none
  let some index := module.members.head? | return none
  let some (calleeName, calleeCode, rest) := site? module.evaluation index context.code
    | return none
  let functions := module.evaluation.functions
  let some ((calleeWitness, calleeCost), (witness, cost)) :=
      plans functions context.code calleeCode rest
    | return none
  let statics := tables functions context.code calleeCode
  let headroom := calleeCost + cost
  attemptOr (limits := false) (do
    let ns := certileanNamespace (← getEnv) context.f
    let inlineName := ns ++ `inline_closure
    let inlineHeartbeats ← hooks.addTheorem inlineName
      (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) context.inputE)
        (mkConst ``Bool.true))
      trueRefl
      s!"The input `{ns ++ `input}` of `{context.f}` is evaluated with the inline-closure header \
        (`Config.lp64InlineClosure`)."
    let inlineE := mkConst inlineName
    let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) context.inputE
    let declarationType ← inferType context.declarationE
    let (added, memberHeartbeats) ← Module.addMembers hooks module true
    let some position := added.findIdx? (·.name == calleeName)
      | throwError "tagged call: {calleeName} is not a member"
    let member := added[position]!
    let declarations := context.declarationE :: (added.map fun member =>
      mkApp (mkConst ``Closing.Input.declaration) member.input).toList
    let declarationsE ← mkListLit declarationType declarations
    let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE
    let headerBuiltE ← mkAppM ``inlineHeader_eq #[inlineE]
    let programE := mkApp2 (mkConst ``Closing.Input.headerProgram) context.inputE inlineE
    let runtimeE := mkApp2 (mkConst ``Closing.Input.headerRuntime) context.inputE inlineE
    let callerE ← Module.generatedCalleeE true context.inputE (mkConst context.readyName)
      programE runtimeE
    let calleeE ← Module.generatedCalleeE true member.input member.ready programE runtimeE
    let pointersE ← Statics.staticsExpr statics
    let valueType ← mkArrow (mkConst ``Name) (mkConst ``SourceValue)
    let oncesE ← mkListLit (mkApp (mkConst ``OnceTarget) programE) []
    let runName := ns ++ `run_ready
    let calleeRunName := ns ++ `callee ++ calleeName ++ `run_cases
    let names := statics.toList.map (·.1)
    let (calleeRunHeartbeats, runHeartbeats, refinesType, refinesValue) ←
      withLocalDeclD `value valueType fun value => do
        let staticsE := mkApp2 (mkConst ``StaticValues.mk) pointersE value
        let cellsE := mkApp3 (mkConst ``OnceTarget.statics) programE oncesE value
        let storedE := mkApp2 (mkConst ``StaticValues.storedWithCells) staticsE cellsE
        let profileE ← mkAppM ``BodyProfile.headerWarmClosed
          #[certificateE, ← mkListLit (mkConst ``String) [], headerBuiltE, globalsE, storedE,
            declarationsE]
        let arguments := (← inferType profileE).getAppArgs
        unless arguments.size == 5 do throwError "tagged call: unexpected type of the profile"
        let idsE := arguments[2]!
        let primitivesE := arguments[4]!
        let factsE ← mkAppOptM ``ReleaseFacts.of_inlineBuild
          #[arguments[0]!, idsE, none, none, headerBuiltE]
        let releaseE ← mkAppM ``Option.some #[← mkAppM ``PLift.up #[factsE]]
        let decHeaderE ← mkAppM ``Option.some
          #[← mkAppM ``PLift.up #[← mkAppM ``EndToEnd.inlineDecrementHeader #[headerBuiltE]]]
        let targetType := mkApp4 (mkConst ``RunCallTarget) programE runtimeE idsE primitivesE
        let noCalls ← mkAppOptM ``List.nil #[some targetType]
        let mut v ← appNamed ``BodyProfile.checkRunTaggedCall_closedCases
          [(`certified, certificateE), (`globals, globalsE), (`P, declarationsE),
            (`statics, staticsE), (`onces, oncesE), (`caller, callerE), (`callee, calleeE),
            (`runCalls, noCalls), (`calleeRunCalls, noCalls), (`profile, profileE),
            (`calleeProfile, profileE), (`release, releaseE), (`calleeRelease, releaseE),
            (`decHeader, decHeaderE), (`calleeDecHeader, decHeaderE),
            (`witness, ← Body.witnessExpr witness),
            (`calleeWitness, ← Body.witnessExpr calleeWitness),
            (`strict, mkConst ``Bool.false), (`headroom, mkNatLit headroom),
            (`finalHeadroom, mkNatLit 0), (`calleeHeadroom, mkNatLit headroom),
            (`calleeFinalHeadroom, mkNatLit cost)]
          [mkApp2 (mkConst ``Closing.Input.headerObjectTagLayer) context.inputE inlineE]
        -- The member's run check, at every value of the statics.
        let calleeRunType := pointersOf (← instantiateMVars (← premiseType v))
        let calleeRunHeartbeats ← hooks.addTheorem calleeRunName
          (← mkForallFVars #[value] calleeRunType) (← mkLambdaFVars #[value] trueRefl)
          s!"The body of `{calleeName}`, a member of the module of `{context.f}` that begins \
            with object `cases`, passes the strict run check `BodyProfile.checkRunCases` on its \
            parameters, all owned, from headroom {headroom} to {cost}, beside the ground statics \
            {names}, under the profile `BodyProfile.headerWarmClosed` of the program certificate \
            in the warm closed model of the module, at every value of the statics, on the \
            witness `{Body.witnessFormat calleeWitness}`: one kernel evaluation."
        v := mkApp v (mkApp (mkConst calleeRunName) value)
        v := mkApp v (← reflOf (← premiseType v))
        v := mkApp v (← reflOf (← premiseType v))
        v := mkApp v (← mkDecideProof (pointersOf (← premiseType v)))
        v := mkApp v (← mkDecideProof (← premiseType v))
        v := mkApp v trueRefl
        let cellsTypedE ← Term.elabTermEnsuringType (← `(fun _ member => nomatch member))
          (some (← premiseType v))
        Term.synthesizeSyntheticMVarsNoPostponing
        v := mkApp v (← instantiateMVars cellsTypedE)
        v := mkApp v (mkApp (mkConst ``Closing.Input.identifier) member.input)
        let lookupType ← premiseType (mkApp (mkConst ``Closing.Input.function_mem) member.input)
        let some (_, _, lookupRight) := lookupType.eq?
          | throwError "tagged call: unexpected statement {lookupType}"
        v := mkApp v
          (mkApp2 (mkConst ``Closing.Input.function_mem) member.input (← mkEqRefl lookupRight))
        v := mkApp v (← Module.memOf declarationsE (position + 1))
        v := mkApp v (← mkDecideProof (← premiseType v))
        let unstoredE ← appNamed ``StaticValues.unstored_of_names
          [(`statics, staticsE), (`cells, cellsE), (`P, declarationsE)] []
        v := mkApp v
          (mkApp unstoredE (← mkDecideProof (pointersOf (← premiseType unstoredE))))
        let primitiveType ← premiseType v
        v := mkApp v (← forallTelescope primitiveType fun binders conclusion => do
          let some called := binders.back? | throwError "tagged call: unexpected {primitiveType}"
          let notMember := mkApp (mkConst ``Source.Model.Prim.not_of_not_mem) (toExpr calleeName)
          let notCalled := mkAppN notMember
            ((#[← mkDecideProof (← premiseType notMember)] ++ binders.pop))
          mkLambdaFVars binders
            (mkApp4 (mkConst ``absurd [0]) (← inferType called) conclusion called notCalled))
        v := mkApp v (← reflOf (← premiseType v))
        -- The caller's check, at every value of the statics.
        let runType := pointersOf (← instantiateMVars (← premiseType v))
        let runHeartbeats ← hooks.addTheorem runName (← mkForallFVars #[value] runType)
          (← mkLambdaFVars #[value] trueRefl)
          s!"The body `{ns ++ `code}` of `{context.f}` begins with a call of `{calleeName}` and \
            passes `BodyProfile.checkRunTaggedCall` on its parameters, all owned, from headroom \
            {headroom} to 0, against the tagged run call target \
            `TaggedRunCallTarget.ofClosedCases` of the member's check `{calleeRunName}`, beside \
            the ground statics {names}, under the profile `BodyProfile.headerWarmClosed` of the \
            program certificate in the warm closed model of the module, at every value of the \
            statics, on the witness `{Body.witnessFormat witness}`: one kernel evaluation."
        v := mkApp v (mkApp (mkConst runName) value)
        v := mkApp v (← mkDecideProof (pointersOf (← premiseType v)))
        v := mkApp v (← mkDecideProof (← premiseType v))
        v := mkApp v trueRefl
        let proof ← instantiateMVars v
        let type_ ← instantiateMVars (← inferType proof)
        return (calleeRunHeartbeats, runHeartbeats, ← mkForallFVars #[value] type_,
          ← mkLambdaFVars #[value] proof)
    let refinesHeartbeats ← hooks.addTheorem context.refinesName refinesType refinesValue
      s!"The Clight function `{ns ++ `function}` of the program of the C file of `{context.f}` \
        checked against the inline-closure header refines the impure LCNF body `{ns ++ `code}` of \
        the declaration of `{context.f}`, which begins with a call of the member \
        `{calleeName}` of its module whose body begins with object `cases`, beside the ground \
        statics {names} (`TaggedStaticsCountedRefines` from headroom {headroom} to 0 at every \
        value of {names}, compiler IR → C refinement, from `{runName}` and `{calleeRunName}` by \
        `BodyProfile.checkRunTaggedCall_closedCases`), with the premise \
        {premise headroom true false true}: in the warm closed model of the module, whose reads \
        of the statics return their values and whose calls of its declarations run their \
        bodies, every terminating run of the body entered with arguments of the parameter types \
        is a `CountedClightCallReturnAt` of the function in `clightModel \
        (Closing.Input.headerProgram {ns ++ `input} {inlineName}) (Closing.Input.headerRuntime \
        {ns ++ `input} {inlineName})` at the generated-main projection identifiers, whose result \
        has the generated type of the declaration's result type, and whose releases of owned \
        objects, final ones included, are the external lean_dec or lean_dec_ref with its cold \
        release."
    return some { headroom, statics := true, tagged := true,
                  theorems := #[(inlineName, inlineHeartbeats)] ++ memberHeartbeats ++
                    #[(calleeRunName, calleeRunHeartbeats), (runName, runHeartbeats),
                      (context.refinesName, refinesHeartbeats)] })
    fun error => do
      stepFails ((certileanNamespace (← getEnv) context.f).str "tagged call route") error
      return none

end CertiLean.Tactic.Certify.TaggedCall
