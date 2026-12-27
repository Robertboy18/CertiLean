/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Join.Data
public import CertiLean.Tactic.Certify.JoinedModule
public import CertiLean.Tactic.Certify.Scalar.Prefix
public import CertiLean.Tactic.Certify.Verdict.Claims
public import CertiLean.Tactic.Certify.Verdict.State

/-!
# The claim of the join route with call `let`s

`joinCallsClaim` states `f.certified.refines` for a body with join points that calls functions of `lean.h`,
reads closed constants or once cells, or calls the members of its module. It is meta code and states no
theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

/-- The claim of the join route with call `let`s, or of the joined module route in its place. -/
def joinCallsClaim (stated : Stated) (progress : Progress) : DecisionM Progress := do
    let { spent, f, ns, recording, recordE, inline, configName, flags, evaluation, evaluationE, validName,
          checksName, index, code, inputE, readyName, programE, functionE, paramsE, codeE, headers,
          linksName, linkedE, refinesName, .. } := stated
    let { joinDataHeader, .. } := flags
    let push := stated.push
    let moduleContext := stated.moduleContext
    let mut { kernelHeartbeats, mark, totalReason?, joinedTaken, .. } := progress
    let { returnsKernel, .. } := progress
    if inline && !joinDataHeader then
      reject "S (selection)" s!"joinCalls: the join route with call `let`s states its claim for \
        an input with no inline closure (`Closing.Input.CalleeEntryReady.joinCallsRefine_profile`)"
    -- Its call table has the functions of `lean.h` with a header row (`headers`) as targets.
    let untargeted := Calls.untargetedCallees headers code
    if joinDataHeader && !untargeted.isEmpty then
      reject "S (selection)" s!"joinCalls: the body of {f} calls {untargeted}, for which the call \
        table of the join route with projections has no target"
    let inline? ← if joinDataHeader then some <$> Verdict.addInlineClosure f ns inputE
      else pure none
    -- A body whose spine starts with field reads takes the prefix route (`ScalarPrefix.claim`).
    let scalarPrefix := inline?.isSome && ScalarPrefix.prefixRead code
    -- With calls of other functions of the C file, the joined module route over the module of
    -- the body (`JoinedModule.attempt?`) states `refines` (below).
    let joined? ← match if untargeted.isEmpty then none
        else Module.members? evaluation index with
      | none => pure none
      | some members => some <$> (JoinedModule.attempt?
          hooks
          (moduleContext members)
          (mkConst readyName) false : DecisionM _)
    let joinedCosts? := joined?.bind Except.toOption
    joinedTaken := joinedCosts?.isSome
    if joinedCosts?.isNone && !untargeted.isEmpty then
      let joinedReason := match joined? with
        | some (.error reason) => s!"; the joined module route does not take the module: {reason}"
        | _ => ""
      reject "S (selection)" s!"joinCalls: the body of {f} calls {untargeted}, for which the call \
        table of the join route with call `let`s has no target: its targets are the functions of \
        `lean.h` with a header row (`Closing.Input.joinCallCheck`){joinedReason}"
    let inputProgramE := match inline? with
      | some inlineE => JoinData.programE inputE inlineE
      | none => mkApp (mkConst ``Closing.Input.program) inputE
    let declarations ← inPhase "I (instantiation)" <|
      mkListLit (← inferType paramsE) [paramsE]
    let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarations
    -- The header targets (`headers`) are linked to the declaration's function, with no link when
    -- there is none (`Closing.Input.linkedFunctions` at `[]`).
    let joinLinksE := if headers.isEmpty then mkApp (mkConst ``List.nil [0]) Calls.linkType
      else mkConst linksName
    let joinLinkedE := if headers.isEmpty then Calls.externLinksNil
      else Calls.externLinked headers (mkConst linksName) linkedE
    -- At closed reads the call table includes their statics. Flat constructor literals without
    -- header calls retain the initial-memory claim; the other reads have `StaticCallRefinesAt`
    -- from every caller world that places them.
    let joinReads := Statics.staticReads evaluation.functions code
    let joinConstructorRuns := joinedCosts?.isNone && headers.isEmpty && !joinReads.isEmpty &&
      Statics.heapValued evaluation.functions joinReads &&
      EmitC.ToClight.flatConstructorStatics evaluation.unit.items joinReads.toList &&
      Statics.constructorLiterals recording.internalized.declarations joinReads
    -- At once reads of closed terms in a body with no closed scalar read (`Once.onceReadsWithin`),
    -- the call table has their once targets (`Once.targetE`), its function map is the lookup of
    -- the links, and the claim is `OnceCallRefines` from every caller world whose once cells are
    -- warm (`Closing.Input.CalleeEntryReady.joinOncesRefine_profile`).
    let joinOnces := if joinReads.isEmpty then
        Once.onceReadsWithin recording evaluation.functions code
      else []
    if inline?.isSome && !(joinReads.isEmpty && joinOnces.isEmpty) then
      reject "S (selection)" s!"joinCalls: the body of {f} reads closed terms, which the join \
        route with projections does not take"
    let functionsE ← if joinReads.isEmpty && joinOnces.isEmpty && !scalarPrefix then
        pure (mkApp2 (mkConst ``Closing.Input.linkedFunctions) inputE joinLinksE)
      else inPhase "I (instantiation)" (Statics.linkedFunctionsExpr joinLinksE)
    let profileE ← match inline? with
      | some inlineE => JoinData.profileE inputE inlineE globalsE
      | none =>
        Module.profileAtInput inputE
          (mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.BodyProfile.dispatcher)
            inputProgramE globalsE)
    let namesNodupE ← inPhase "I (instantiation)" do
      mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
        #[none, none, none, none, none, none, none, none,
          mkApp (mkConst ``Closing.Input.programCertificate) inputE]
    let joinTargetsE ← mkListLit (mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.CallTarget)
      inputProgramE functionsE) (headers.map (·.target inputProgramE functionsE namesNodupE))
    let joinStaticsE? ← if joinReads.isEmpty then pure none else inPhase "I (instantiation)" do
      let staticsName := ns ++ `statics
      let staticsE ← Statics.staticsExpr joinReads
      addDefinition staticsName (← inferType staticsE) staticsE (Statics.staticsDoc f)
      pure (some (mkConst staticsName))
    let joinOnceTargetsE ← inPhase "I (instantiation)" do
      mkListLit (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.OnceTarget) inputProgramE)
        (← joinOnces.mapM fun read => do
          let targetE ← Once.targetE inputE read
          pure targetE)
    let moduleE := match joinStaticsE? with
      | none => if joinOnces.isEmpty then
          mkApp3 (mkConst ``CompCert.V318.Concrete.Runtime.BodyModule.ofTargets)
            inputProgramE functionsE joinTargetsE
        else mkApp5 (mkConst ``CompCert.V318.Concrete.Runtime.BodyModule.mk)
          inputProgramE functionsE joinTargetsE
          (mkApp (mkConst ``List.nil [0])
            (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Name)
              (mkConst ``CertiLean.CompCert.V318.Clight.Ident)))
          joinOnceTargetsE
      | some staticsE => mkApp5 (mkConst ``CompCert.V318.Concrete.Runtime.BodyModule.mk)
          inputProgramE functionsE joinTargetsE staticsE
          (mkApp (mkConst ``List.nil [0])
            (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.OnceTarget) inputProgramE))
    let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
      (mkConst ``CertiLean.Source.Model.prims) globalsE
    let extraCheckE := mkAppN (mkConst (if !joinReads.isEmpty then ``Closing.Input.joinStaticCheck
        else if !joinOnces.isEmpty then ``Closing.Input.joinOnceCheck
        else ``Closing.Input.joinCallCheck))
      #[inputE, mkApp (mkConst ``EndToEnd.dispatcher) inputProgramE,
        mkConst ``EndToEnd.dispatcherIds, mkApp (mkConst ``Closing.Input.header) inputE,
        primitivesE, functionsE, profileE, moduleE]
    let extraCheckE ← if inline?.isSome then JoinData.checkE inputE profileE moduleE declarations
      else pure extraCheckE
    let arityE := mkApp (mkConst ``Closing.lineArity)
      (mkApp (mkConst ``Closing.Input.directContext) inputE)
    let trueE := mkConst ``Bool.true
    let reflE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) trueE
    -- `Eq.refl true` at the type `e = true` (an expected-type hint, which the kernel checks).
    let isTrue (e : Expr) : Expr :=
      mkApp2 (mkConst ``id [Level.zero])
        (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) e trueE) reflE
    let bodyE := ScalarPrefix.bodyE scalarPrefix inputE extraCheckE arityE isTrue
    -- `profile.field.isSome = true` for a header field of the profile, which the kernel decides.
    let profileArguments := (← inferType profileE).getAppArgs.push profileE
    let headerIsSome (field : Name) : MetaM Expr := do
      let value := mkAppN (mkConst field) profileArguments
      let type := (← whnfR (← inferType value)).appArg!
      return isTrue (mkApp2 (mkConst ``Option.isSome [0]) type value)
    let boxesE ← headerIsSome ``CompCert.V318.Concrete.Runtime.BodyProfile.scalarBoxHeader
    let setterE ← headerIsSome ``CompCert.V318.Concrete.Runtime.BodyProfile.setterHeader
    let profileText := Module.profileDoc (← Module.inputFiltered inputE) "BodyProfile.dispatcher"
    let kernel ← if let some costs := joinedCosts? then
      pure ({ heartbeats := costs.foldl (· + ·.2) 0 } : KernelCost)
    else if let some inlineE := inline? then inPhase "I (instantiation)" do
      let (type, value) ← ScalarPrefix.claim scalarPrefix inputE inlineE (mkConst readyName)
        joinLinksE joinLinkedE moduleE bodyE declarations functionE paramsE codeE
      addTheorem refinesName type value
        (ScalarPrefix.claimDoc scalarPrefix (specName (← getEnv) f) paramsE.constName!)
    else if let some staticsE := joinStaticsE? then inPhase "I (instantiation)" do
      if joinConstructorRuns then
        let declarationsE ← mkAppM ``Array.toList #[mkApp
          (mkConst ``CertiLean.EmitC.Resolve.InternalizedDeclarations.declarations)
          (mkApp (mkConst ``CertiLean.EndToEnd.Recording.internalized) recordE)]
        let (type, value) ← Statics.joinedConstructorRunsClaim inputE (mkConst readyName)
          joinLinksE joinLinkedE profileE moduleE bodyE boxesE setterE staticsE programE
          declarationsE functionE paramsE codeE joinReads
        addTheorem refinesName type value (Statics.constructorRunsDoc ns f paramsE.constName!)
      else do
        let (type, value) ← withLocalDeclD `value (← mkArrow (mkConst ``Name)
          (mkConst ``CompCert.V318.Concrete.Runtime.SourceValue))
          fun value => do
            let type := mkAppN (mkConst ``StaticCallRefinesAt)
              #[programE, mkApp (mkConst ``Closing.Input.directContext) inputE,
                mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.StaticValues.mk) staticsE value,
                functionE, paramsE, codeE]
            let proof := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.joinStaticsRefineAt_profile)
              #[inputE, mkConst readyName, joinLinksE, joinLinkedE, profileE, moduleE, reflE, reflE,
                bodyE, boxesE, setterE, value]
            return (← mkForallFVars #[value] type, ← mkLambdaFVars #[value] proof)
        addTheorem refinesName type value
          s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
            the impure LCNF body `{ns ++ `code}` of the declaration `{paramsE.constName!}` of \
            `{f}`, which declares join points, calls other functions and reads the closed \
            constants `{staticsE.constName!}`, with its calls closed over those statics, for every \
            source value of each, from every caller world that places them at the signatures of \
            the context of the declaration (`EndToEnd.StaticCallRefinesAt`). The kernel evaluates \
            the body check `Closing.Input.joinStepsBodyWith` with the `let` check \
            `Closing.Input.joinStaticCheck` at the profile of the validator and the call table of \
            the header targets and the statics.{profileText}"
    else if !joinOnces.isEmpty then inPhase "I (instantiation)" do
      let partialE := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.joinOncesRefine_profile)
        #[inputE, mkConst readyName, joinLinksE, joinLinkedE, profileE, moduleE, reflE, reflE,
          bodyE, boxesE, setterE]
      let partialType ← inferType partialE
      let (type, value) ← withLocalDeclD `value partialType.bindingDomain! fun value => do
        let typedType := (← whnfR (← Meta.instantiateForall partialType #[value])).bindingDomain!
        withLocalDeclD `typed typedType fun typed => do
          let conclusion ← Meta.instantiateForall partialType #[value, typed]
          let type := mkAppN (mkConst ``EndToEnd.OnceCallRefines)
            #[programE, conclusion.getAppArgs[1]!, functionE, paramsE, codeE]
          return (← mkForallFVars #[value, typed] type,
            ← mkLambdaFVars #[value, typed] (mkApp2 partialE value typed))
      addTheorem refinesName type value
        s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
          the impure LCNF body `{ns ++ `code}` of the declaration `{paramsE.constName!}` of \
          `{f}`, which declares join points, calls other functions and reads the once cells of \
          {Once.namesText (joinOnces.map (·.name))}, with its calls closed over those cells, for \
          every source value of each at its IR type, from every caller world in which the cells \
          are warm (`EndToEnd.OnceCallRefines`). The kernel evaluates the body check \
          `Closing.Input.joinStepsBodyWith` with the `let` check `Closing.Input.joinOnceCheck` at \
          the profile of the validator and the call table of the header targets and the once \
          targets.{profileText}"
    else inPhase "I (instantiation)" do
        addTheorem refinesName
          (mkAppN (mkConst ``CallRefines) #[programE, functionE, paramsE, codeE])
          (mkAppN (mkConst ``Closing.Input.CalleeEntryReady.joinCallsRefine_profile)
            #[inputE, mkConst readyName, joinLinksE, joinLinkedE, profileE, moduleE, bodyE, boxesE,
              setterE])
          s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
            the impure LCNF body `{ns ++ `code}` of the declaration `{paramsE.constName!}` of \
            `{f}`, which declares join points and calls other functions, with its calls closed \
            (`EndToEnd.CallRefines`): in the model of the top-half primitives whose calls of the \
            declaration run its body, every terminating run of the body entered with arguments \
            of the parameter types is a `ClightCallRun` of the function in \
            `clightModel {ns ++ `program} (EndToEnd.dispatcher {ns ++ `program})` whose result \
            has the generated type of the declaration's result type. The kernel evaluates the \
            body check `Closing.Input.joinStepsBodyWith` with the call `let` check \
            `Closing.Input.joinCallCheck` at the profile of the validator and the call table of \
            the header targets.{profileText}"
    kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
    push (← StepCost.since mark "refines" [refinesName] kernel)
    mark ← Mark.now
    -- At once reads that are all scalar once reads at the head of the body, the join route with
    -- once reads also states `refines_cold` from every caller world whose cells are cold or warm,
    -- when the kernel accepts it within the heartbeats left, and keeps the warm claim alone
    -- otherwise (`Verdict.joinColdClaim`).
    let joinCold ← Verdict.joinColdClaim joinOnces recording code codeE evaluation kernel
        inputProgramE inputE globalsE primitivesE functionsE moduleE arityE isTrue readyName
        programE functionE paramsE joinLinksE joinLinkedE reflE ns f
        (Once.addNoPremiseClaim spent configName evaluation recordE evaluationE
          (mkConst validName) (mkConst checksName) ns f)
    if let .proved coldKernel := joinCold then
      kernelHeartbeats := kernelHeartbeats.push ("refines_cold", coldKernel.heartbeats)
    totalReason? := some <| if joinConstructorRuns then
        s!"the join route states no scalar total; {refinesName} gives the initial-memory \
          constructor literals and concrete runs for selections accepted by casesReturn?"
      else if let some staticsE := joinStaticsE? then
        s!"the join route with call lets states no total; {refinesName} has the premise that the \
          caller world places the statics {staticsE.constName!} (StaticValues.PlacedAt)"
      else if !joinOnces.isEmpty then
        s!"the join route with call lets states no total; {refinesName} has the premise that the \
          once cells of the caller world are warm (OnceStatics.Warm)" ++ (match joinCold with
          | .proved _ => s!"; {ns ++ `refines_cold} holds from a caller world whose once cells \
              are cold or warm (OnceStatics.ColdOrWarm caller) under the premise that their \
              initializers refine the values (OnceInitRefines)"
          | .failed error => s!"; the attempt at the cold claim refines_cold failed: {error}"
          | .notApplicable => "")
      else s!"the join route with call lets states no total; {refinesName} holds for every \
        terminating run of the body"
    push (← StepCost.since mark "returns" [] returnsKernel)
    mark ← Mark.now
    return { progress with kernelHeartbeats, mark, totalReason?, joinedTaken }

end CertiLean.Tactic.Certify.Verdict
