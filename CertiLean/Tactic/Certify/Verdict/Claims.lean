/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Calls
public import CertiLean.EndToEnd.Certify.ArrayClosing
public import CertiLean.EndToEnd.Certify.ArrayCounted
public import CertiLean.Tactic.Certify.Calls.IntArith
public import CertiLean.Tactic.Certify.Calls.OfBitVec
public import CertiLean.Tactic.Certify.Closure.Route
public import CertiLean.Tactic.Certify.Contract.Module
public import CertiLean.Tactic.Certify.Contract.Once
public import CertiLean.Tactic.Certify.Counted
public import CertiLean.Tactic.Certify.Covered.Contract
public import CertiLean.Tactic.Certify.Covered.ReadRoute
public import CertiLean.Tactic.Certify.Covered.Route
public import CertiLean.Tactic.Certify.Join.Data
public import CertiLean.Tactic.Certify.JoinedModule
public import CertiLean.Tactic.Certify.Nat.ArithCalls
public import CertiLean.Tactic.Certify.Once.InitCalls
public import CertiLean.Tactic.Certify.RunCheck
public import CertiLean.Tactic.Certify.SelfTail
public import CertiLean.Tactic.Certify.Total.Option
public import CertiLean.Tactic.Certify.Total.Values
public import CertiLean.Tactic.Certify.Warm.Module
public import CertiLean.Tactic.Certify.Wrapper

/-!
# The claims after the refinement of the certification decision

Blocks of `certifyRecordedCostingWithRoots` (`Tactic.Certify.Verdict`) that build a claim after the
theorem `refines`: the theorem `returns` of the object fragment (`objectReturnsClaim`) and of the
scalar fragment (`scalarReturnsClaim`), and the cold claim of the join route with once reads
(`joinColdClaim`), each over the values of the decision that it reads. It is meta code and states no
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

/--
The statement, the proof and the docstring of the theorem `returns` of the object fragment, whose
parameter `parameter` is an `Option UInt32` (`EndToEnd.ObjectReturns`): when the ways through the
body `code` (`resultsOf`, with the payload of the parameter read as `UInt32.toNat n`) are two, at
the tags 0 and 1 of the parameter, a conjunct for `none` and one for `some n` at every `n : UInt32`,
each with the value that the call returns (`Closing.Input.objectReturns_uint32` at a `UInt32`
result, else `Closing.Input.objectReturns`); none otherwise.
-/
def objectReturnsClaim (parameters : List (Param Purity.impure)) (code : Code Purity.impure)
    (parameter body inputE objectFragmentE : Expr) (readyName : Name) (programE functionE : Expr)
    (ns : Name) : DecisionM (Option (Expr × Expr × String)) :=
  inPhase "I (instantiation)" do
    let some fvarId := parameters.head?.map (·.fvarId) | return none
    let uint32 := mkConst ``UInt32
    withLocalDeclD `n uint32 fun n => do
      let fields := [((fvarId, 1), [mkApp (mkConst ``UInt32.toNat) n])]
      let some paths ← resultsOf [fvarId] [] fields [] [] [] code | return none
      let tags := paths.map fun path => path.fixed.lookup fvarId
      unless tags == [some 0, some 1] do return none
      let conjuncts ← (paths.zip [none, some n]).mapM fun (path, value?) => do
        let o := match value? with
          | none => mkApp (mkConst ``Option.none [Level.zero]) uint32
          | some n => mkApp2 (mkConst ``Option.some [Level.zero]) uint32 n
        let entry := mkApp2 (mkConst ``CertiLean.EndToEnd.objectEntryState) parameter o
        let ran := mkApp2 (mkConst ``CertiLean.EndToEnd.run) entry body
        let snd ← mkAppOptM ``Prod.snd
          #[mkConst ``CertiLean.Runtime.Value, mkConst ``CertiLean.Runtime.State]
        let finalState ← mkAppM ``Option.getD
          #[(← mkAppM ``Option.map #[snd, ran]), mkConst ``CertiLean.Runtime.State.empty]
        let readBack? := do
          let read ← path.result.app1? ``CertiLean.Runtime.Scalar.uint32
          let payload ← read.app1? ``Nat.toUInt32
          payload.app1? ``UInt32.toNat
        let (result, value) ← match readBack? with
          | some read => pure (mkApp (mkConst ``CertiLean.Runtime.Scalar.uint32) read,
              mkAppN (mkConst ``Closing.Input.objectReturns_uint32)
                #[inputE, objectFragmentE, mkConst readyName, o, read, finalState,
                  (← mkEqRefl ran)])
          | none => pure (path.result, mkAppN (mkConst ``Closing.Input.objectReturns)
              #[inputE, objectFragmentE, mkConst readyName, o, path.result, finalState,
                (← mkEqRefl ran)])
        let type := mkAppN (mkConst ``ObjectReturns) #[programE, functionE, o, result]
        let free := value?.toArray
        let text := s!"{if free.isEmpty then "" else "for all `n : UInt32`, "}the call on \
          `(objectArgument initialMemory ({← ppExpr o})).2` returns the Clight value of \
          `{← ppExpr result}`"
        return (← mkForallFVars free type, ← mkLambdaFVars free value, text)
      let [(noneType, noneValue, noneText), (someType, someValue, someText)] := conjuncts
        | return none
      let type := mkApp2 (mkConst ``And) noneType someType
      let value := mkApp4 (mkConst ``And.intro) noneType someType noneValue someValue
      let doc := s!"For each constructor of `Option UInt32`, a conjunct: {noneText}; \
        {someText} (`EndToEnd.ObjectReturns`), where the call is the one of \
        `{ns ++ `function}` in `{ns ++ `program}`: from every memory `initialMemory` \
        and continuation `continuation` of `IsScalarRuntimeLayer.extend base` for every \
        base runtime interface `base`, Clight steps reach the returning state with that \
        value and the continuation `continuation.callContinuation`."
      return some (type, value, doc)

/--
The cold claim `refines_cold` of the join route with once reads: `OnceColdCallRefines` from every
caller world whose once cells are cold or warm, under the premise `OnceInitRefines` of each
initializer, at the profile `BodyProfile.onceCold` of the runtime with the cold paths
(`Closing.Input.CalleeEntryReady.joinOncesColdRefine_profile`). It is
`Once.ColdOutcome.notApplicable` when the once reads `joinOnces` are none or the recording is cut,
and otherwise the outcome of `Once.tryCold` on the attempt, which adds the theorem when the once
reads are all scalar once reads at the head of the body `code`, after the join declarations at its
head, if any (`Once.headJoins`), whose bodies read no once cell, and before a body with no once read
(`Once.headReads`), and when twice the kernel time `kernel` of the warm claim fits in the heartbeats
left (`needHeartbeats`); `failed` keeps the error of an attempt that throws, with the
environment restored. After the theorem, the attempt adds the claim from the initial memory of the
program, `refines_initial` (`Once.addInitialClaim`), and then `closed` of the closed terms read
(`Once.addNoPremiseClaim`: `refines_initial_closed` or `refines_initial_nested`, that claim with
no premise), whose costs the outcome adds.
-/
def joinColdClaim (joinOnces : List Once.Read) (recording : Recording) (code : Code Purity.impure)
    (codeE : Expr) (evaluation : Evaluation) (kernel : KernelCost)
    (inputProgramE inputE globalsE primitivesE functionsE moduleE arityE : Expr)
    (isTrue : Expr → Expr) (readyName : Name)
    (programE functionE paramsE joinLinksE joinLinkedE reflE : Expr) (ns f : Name)
    (closed : List Name → TermElabM KernelCost := fun _ => pure {}) : TermElabM Once.ColdOutcome :=
  if joinOnces.isEmpty || recording.isCut then pure Once.ColdOutcome.notApplicable
    else withOptions (maxRecDepth.set · recordingRecDepth) <| Once.tryCold (ns ++ `refines_cold) do
      let (joins, afterJoins, afterJoinsE) ← Once.headJoins code codeE
      if joins.any fun (declaration, _) =>
          !(Once.codeReads evaluation.functions declaration.value).isEmpty then
        return none
      let (chain, rest, nextE) ← Once.headReads evaluation.functions afterJoins afterJoinsE
      if chain.isEmpty || !(Once.codeReads evaluation.functions rest).isEmpty then
        return none
      let joinsE ← mkListLit (mkApp (mkConst ``FunDecl) (mkConst ``Purity.impure))
        (joins.map (·.2))
      -- The cold claim costs about the kernel time of the warm claim again.
      needHeartbeats (2 * 1000 * kernel.heartbeats)
      let coldRuntimeE := mkApp (mkConst ``EndToEnd.onceColdDispatcher) inputProgramE
      let coldProfileE ← Module.profileAtInput inputE
        (mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.BodyProfile.onceCold)
          inputProgramE globalsE)
      let coldCheckE := mkAppN (mkConst ``Closing.Input.joinOnceCheck)
        #[inputE, coldRuntimeE, mkConst ``EndToEnd.dispatcherIds,
          mkApp (mkConst ``Closing.Input.header) inputE, primitivesE, functionsE, coldProfileE,
          moduleE]
      let coldBodyE := mkAppN (mkConst ``Closing.Input.JoinStepsBody.of_check)
        #[inputE, coldCheckE, arityE, isTrue
          (mkAppN (mkConst ``Closing.Input.joinStepsBodyWith) #[inputE, coldCheckE, arityE])]
      let coldArguments := (← inferType coldProfileE).getAppArgs.push coldProfileE
      let coldHeaderIsSome (field : Name) : MetaM Expr := do
        let value := mkAppN (mkConst field) coldArguments
        let type := (← whnfR (← inferType value)).appArg!
        return isTrue (mkApp2 (mkConst ``Option.isSome [0]) type value)
      let coldBoxesE ←
        coldHeaderIsSome ``CompCert.V318.Concrete.Runtime.BodyProfile.scalarBoxHeader
      let coldSetterE ←
        coldHeaderIsSome ``CompCert.V318.Concrete.Runtime.BodyProfile.setterHeader
      let claim (initial? : Option Expr) := Once.refinesColdClaim inputE (mkConst readyName)
        coldBodyE nextE coldBodyE programE functionE paramsE codeE chain (initial? := initial?)
        (claim? := some fun readsE shape apart value typed initRefines => do
          let partialE :=
            mkAppN (mkConst ``Closing.Input.CalleeEntryReady.joinOncesColdRefine_profile)
              #[inputE, mkConst readyName, joinLinksE, joinLinkedE, coldProfileE, moduleE,
                coldBodyE, coldBoxesE, coldSetterE, joinsE, readsE, nextE, shape, apart, reflE]
          -- The check of the joins before the body after the reads, `Eq.refl true` at its
          -- type.
          let checkedType := (← whnfR (← inferType partialE)).bindingDomain!
          return mkAppN partialE
            #[mkApp2 (mkConst ``id [Level.zero]) checkedType reflE, value, typed, initRefines])
      let (type, value) ← claim none
      let coldKernel ← addTheorem (ns ++ `refines_cold) type value
        s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
          the impure LCNF body `{ns ++ `code}` of the declaration `{paramsE.constName!}` of \
          `{f}`, which reads the once cells of \
          {Once.namesText (chain.map (·.1.name))} at its head, after the join points it \
          declares first, if any, and then declares join points and calls other functions, \
          with its calls closed over those cells, from every caller world whose once cells of \
          these closed terms are cold or warm \
          (`EndToEnd.OnceColdCallRefines`, compiler IR → C refinement under the premises \
          `OnceStatics.ColdOrWarm` of the caller world and `EndToEnd.OnceInitRefines` of each \
          initializer), at every map of names to source values whose value at each of these \
          closed terms has its IR type and every internal function that the lowered program \
          defines at the initializer of each, at the runtime \
          `EndToEnd.onceColdDispatcher {ns ++ `program}`, in a final memory that keeps the \
          reserved blocks outside the slots and the cells of these closed terms \
          (`Closing.Input.CalleeEntryReady.joinOncesColdRefine_profile`). The kernel evaluates \
          the body check `Closing.Input.joinStepsBodyWith` with the `let` check \
          `Closing.Input.joinOnceCheck` at the profile `BodyProfile.onceCold` and the check \
          `JoinBodyReady.check` of the joins before the body after the reads with the call \
          `let`s of `Closing.Input.joinCallCheck`. It states nothing on the cells after the call."
      -- The claim from the initial memory, `refines_initial`, after the cold claim.
      let initialKernel ← Once.addInitialClaim ns
        (Once.refinesInitialDoc ns f paramsE.constName! (chain.map (·.1.name))) coldKernel claim
      -- The claim with no premise, `refines_initial_closed`, when the call route certifies
      -- every initializer (`closed`).
      let closedKernel ← closed (chain.map (·.1.name))
      return some { heartbeats := coldKernel.heartbeats + initialKernel.heartbeats +
                      closedKernel.heartbeats
                    milliseconds := coldKernel.milliseconds + initialKernel.milliseconds +
                      closedKernel.milliseconds }

/--
The statement, the proof and the docstring of the theorem `returns` of the scalar fragment
(`EndToEnd.Returns`): one conjunct for each way through the `cases` blocks of the body `code`
(`resultsOf` over the scalar parameters `rows`, bound by `binders`, with the tag counts `counts`
when there is one per parameter), at the numerals of the parameters that the way fixes and for all
the others, each with the Clight value of its result (`Closing.Input.returns`); none when
`resultsOf` finds no way.
-/
def scalarReturnsClaim (binders : List (Name × (Array Expr → TermElabM Expr)))
    (rows : List ScalarRow) (parameters : List (Param Purity.impure)) (counts : List (Option Nat))
    (code : Code Purity.impure) (params body inputE fragmentE : Expr) (readyName : Name)
    (programE functionE : Expr) (ns : Name) : DecisionM (Option (Expr × Expr × String)) :=
  inPhase "I (instantiation)" <|
    withLocalDeclsD binders.toArray fun variables => do
      let arguments := (rows.zip variables.toList).map fun (row, x) =>
        mkApp (mkConst row.scalarConstructor) x
      let ids := parameters.map (·.fvarId)
      let tagCounts := if counts.length == ids.length then
          (ids.zip counts).filterMap fun (fvarId, count?) => count?.map (fvarId, ·)
        else []
      let some paths ← resultsOf ids tagCounts [] [] (ids.zip arguments) [] code
        | return none
      if paths.isEmpty then return none
      let scalarType := mkConst ``CertiLean.Runtime.Scalar
      let conjuncts ← paths.mapM fun path => do
        let mut fixedVariables := #[]
        let mut numerals := #[]
        for (fvarId, tag) in path.fixed do
          if let some (row, x) := ids.zip (rows.zip variables.toList) |>.lookup fvarId then
            fixedVariables := fixedVariables.push x
            numerals := numerals.push (← mkNumeral row.binderType tag)
        let free := variables.filter (!fixedVariables.contains ·)
        let argumentsE := (← mkListLit scalarType arguments).replaceFVars fixedVariables numerals
        let result := path.result.replaceFVars fixedVariables numerals
        let entry := mkApp2 (mkConst ``CertiLean.EndToEnd.entryState) params argumentsE
        let ran := mkApp2 (mkConst ``CertiLean.EndToEnd.run) entry body
        let typed ← mkEqRefl
          (← mkAppM ``List.map #[mkConst ``CertiLean.Runtime.Scalar.impureType, argumentsE])
        let snd ← mkAppOptM ``Prod.snd
          #[mkConst ``CertiLean.Runtime.Value, mkConst ``CertiLean.Runtime.State]
        let finalState ← mkAppM ``Option.getD
          #[(← mkAppM ``Option.map #[snd, ran]), mkConst ``CertiLean.Runtime.State.empty]
        let value := mkAppN (mkConst ``Closing.Input.returns)
          #[inputE, fragmentE, mkConst readyName, argumentsE, typed, result, finalState,
            (← mkEqRefl ran)]
        let type := mkAppN (mkConst ``Returns) #[programE, functionE, argumentsE, result]
        let binderTexts ← free.toList.mapM fun x => do
          return s!"`{← ppExpr x} : {← ppExpr (← inferType x)}`"
        let quantifier :=
          if binderTexts.isEmpty then "" else s!"for all {", ".intercalate binderTexts}, "
        let text := s!"{quantifier}the call on the Clight values of `{← ppExpr argumentsE}` \
          returns the Clight value of `{← ppExpr result}`"
        return (← mkForallFVars free type, ← mkLambdaFVars free value, text)
      let some (lastType, lastValue, _) := conjuncts.getLast? | return none
      let (type, value) := conjuncts.dropLast.foldr (init := (lastType, lastValue))
        fun (conjunct, proof, _) (rest, restProof) =>
          (mkApp2 (mkConst ``And) conjunct rest,
            mkApp4 (mkConst ``And.intro) conjunct rest proof restProof)
      let texts := conjuncts.map (·.2.2)
      let ways := if conjuncts.length == 1 then s!"{texts.head!.capitalize}"
        else s!"For each way through the `cases` blocks of the body, a conjunct: \
          {"; ".intercalate texts}"
      let doc := s!"{ways} (`EndToEnd.Returns`), where the call is the one of \
        `{ns ++ `function}` in `{ns ++ `program}`: from every memory and continuation \
        `continuation` of every runtime interface, Clight steps reach the returning \
        state with that value and the continuation `continuation.callContinuation`."
      return some (type, value, doc)

end CertiLean.Tactic.Certify.Verdict
