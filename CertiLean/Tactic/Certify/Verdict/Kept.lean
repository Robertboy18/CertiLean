/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.JoinedModule
public import CertiLean.Tactic.Certify.Tagged.Call
public import CertiLean.Tactic.Certify.Verdict.JoinContractModule
public import CertiLean.Tactic.Certify.Verdict.Routes
public import CertiLean.Tactic.Certify.Verdict.State
public import CertiLean.Tactic.Certify.Warm.Module

/-!
# The rejections that the decision keeps before K

`keptRejections` runs the search without node checks on the selected body, before any kernel evaluation. It
rejects a body that no later route may take, and otherwise keeps the reason that the body has when the
routes after K decline it (`Kept`). It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

/-- G before K: the selection `selected?` of the body, which becomes a rejection when only the call route can
take the body, and the rejections that the decision keeps for the routes after K (`Kept`). -/
def keptRejections (frame : Frame) (selection? : Option (Except Rejection BodySelection)) :
    DecisionM (Option (Except Rejection BodySelection) × Kept) := do
  let { f, recording, compiled, flags, candidate?, wrapperCandidate?, closeResidual?, runCases,
        runCasesSeen, .. } := frame
  let { shapedCandidate?, runHeader, coveredHeader, coveredContract, contractModule?, closureHeader,
        countedHeader, .. } := flags
  let applies := frame.applies
  let mut selected? := selection?
  -- The rejection before K of a body that the once route reads first (the holes that its once
  -- reads leave, or its first read when they leave none), which it keeps when the once route does
  -- not take it (`Tactic.Certify.Once`).
  let mut onceRejection? : Option String := none
  -- The rejection before K of a candidate of the contract module route, which it keeps when the
  -- route does not take it.
  let mut contractModuleRejection? : Option String := none
  -- The rejection in G before K of a callee route body that the call route may take
  -- (`callsCandidate?`, outside the closure route), which goes on to the call route after K and
  -- keeps this rejection when the call route does not take it.
  let mut holeRejection? : Option String := none
  -- The reason why the search without node checks leaves the holes of a callee route body to the
  -- contract or array route (`uncheckedHoleRejection?` at `contract := false`), which the
  -- rejection keeps when the residual of the body stays open after K.
  let mut leftHoleReason? : Option String := none
  -- The rejection in G before K of a body that the call route may not take, whose module the
  -- joined module route with `f` of the line route may take (`JoinedModule.lineCandidate`), which
  -- it keeps when that route does not take it.
  let mut joinedRejection? : Option String := none
  -- The rejection in G before K of a body of the line route that neither the call route nor the
  -- joined module route may take, whose module has a member that reads ground statics or once
  -- cells (`WarmModule.readsAny`), when the search with the tables of the module leaves no hole
  -- in its bodies (`WarmModule.takesBodies`): the warm module route tries it, and the body keeps
  -- this rejection when that route does not take it.
  let mut warmRejection? : Option String := none
  -- The rejection of a callee route body of the line route with holes that begins with a call of
  -- a member of its module whose body begins with object `cases` (`TaggedCall.candidate`), when
  -- no route before it may take the body: the tagged call route tries it, and the body keeps this
  -- rejection when that route does not take it.
  let mut taggedRejection? : Option String := none
  -- The selection of a callee route body with holes whose module has a member that reads ground
  -- statics or once cells (`WarmModule.readsAny`), or that the joined module route with `f` of the
  -- line route may take: when the call route does not take the body, the warm or the joined
  -- module route tries it, and the body keeps the call route's rejection when neither takes it
  -- (`warmFailure`).
  let mut warmSelection? : Option BodySelection := none
  let warmFailure ← IO.mkRef (none : Option Rejection)
  -- G before K, when no tactic closes residuals: a callee route body with a hole of the search
  -- without node checks (`uncheckedHoleRejection?`) or a `pap` of `Counted.papRejection?`. A
  -- shaped candidate whose arms start with field reads (`Shaped.Candidate.scalarReads`) leaves a
  -- hole at each read, which the shaped route's validator takes after K, and so does one whose
  -- arms are counted bodies after field reads (`Shaped.Candidate.countedReads`). A candidate of the
  -- contract route with its own body check (`coveredContract`) goes on to that route, and so
  -- does a wrapper of a member with reset blocks or join points (`RouteFlags.joinsWrapper?`).
  let noFallback := closeResidual?.isNone && wrapperCandidate?.isNone && !runHeader && !coveredHeader &&
      !shapedCandidate?.any (fun candidate => candidate.scalarReads || candidate.countedReads) &&
      !coveredContract && !flags.tableHeader && flags.joinsWrapper?.isNone
  -- The arithmetic and comparison targets of JoinShaped.calleeNodes are all
  -- externs. Other uncovered calls need an acyclic order of members. A join
  -- selected through callsJoin needs at least one member in that order.
  if let some (.ok selection) := selected? then
    let shaped := selection.fragmentText == "joinShaped"
    let needsMembers := flags.callsJoin && frame.memberRoots.isEmpty &&
      (shaped || selection.fragmentText == "joinCalls")
    let shapedOnly := noFallback && frame.inline && !frame.object && shaped &&
      flags.joinMembers?.isNone && flags.coveredJoins?.isNone && !flags.coveredJoinsCalls
    if !selection.callee && (needsMembers || shapedOnly) then
      if let .ok evaluation := compiled then
        let headers ← Calls.lineHeaders evaluation selection.index (mkConst ``Unit.unit)
        let missing := Calls.untargetedCallees headers selection.code
        -- memberOrder? ignores names outside this evaluation. They cannot be
        -- supplied by a member, even if the members it found are acyclic.
        let required := missing.filter (!Source.externNames.contains ·)
        if !required.isEmpty &&
            (required.any (fun name => !evaluation.definitions.any (·.declaration.name == name)) ||
              !(JoinContractModule.memberOrder? evaluation f missing).any
                (fun order => !needsMembers || !order.isEmpty)) then
          rejectUntargeted f missing
  if noFallback then
    if let some (.ok selection) := selected? then
      if selection.callee then
        let module := match compiled with
          | .ok evaluation =>
            if selection.line || applies && selection.papLine &&
                callsClosure evaluation selection.code then
              Module.memberBodies? evaluation selection.index
                (Module.callsItself evaluation selection.index)
            else none
          | .error _ => none
        let headerNames ← match compiled with
          | .ok evaluation =>
            pure ((← Calls.lineHeaders evaluation selection.index (mkConst ``Unit.unit)).map
              fun header => some header.row.function).toArray
          | .error _ => pure #[]
        -- The ground statics of the body (`Statics.staticReads`), with or without header calls:
        -- the search reads them next to the header targets `headerNames`.
        let staticNames := match compiled with
          | .ok evaluation => (Statics.staticReads evaluation.functions selection.code).map (·.1)
          | .error _ => #[]
        -- The once route takes the closed terms that a body reads, with or without header calls
        -- and ground statics, in a recording of at most `Once.maxDeclarations` declarations
        -- (`Once.onceReadsWithin`).
        let onceNames := match compiled with
          | .ok evaluation =>
              ((Once.onceReadsWithin recording evaluation.functions selection.code).map
                (·.name)).toArray
          | .error _ => #[]
        -- On the line route, without calls of other definitions and ground statics, the closure
        -- applications at the head of the body are the counted route's
        -- (`Counted.certifyClosure`): the search reads the body after them, with the header
        -- targets.
        let searched := if (selection.line || selection.papLine) && module.isNone &&
            staticNames.isEmpty then
            { selection with code := Counted.closureTail selection.code countedHeader }
          else selection
        -- With calls of other definitions, the closure applications at the head of the body are
        -- the counted route's on the module of the body (`Counted.certifyClosure` with members):
        -- the search reads the body after them, with one call target per member.
        let searched := if (selection.line || applies && selection.papLine) && module.isSome &&
            staticNames.isEmpty then
            { searched with code := Counted.closureTail searched.code countedHeader }
          else searched
        -- At the inline-closure header, the calls of comparisons of the contract registry before
        -- a `cases` block or in its arms are the counted route's (`Counted.contractSearched?`):
        -- the search reads the body after them.
        let searched := if countedHeader && selection.line && staticNames.isEmpty then
            match Counted.contractSearched? selection.code with
            | some code => { searched with code } | none => searched
          else searched
        let outside := match compiled with
          | .ok evaluation => Statics.outsideReason? evaluation.functions
          | .error _ => fun _ => none
        let searchedModule := if staticNames.isEmpty then
            Verdict.closureMemberBodies countedHeader module else module
        if let some reason :=
            (← uncheckedHoleRejection? f searched searchedModule headerNames staticNames outside
              (moduleStaticNames := ArrayModule.memberStatics compiled module)
              (applies := applies)) <|>
            Counted.papRejection? compiled selection.index then
          -- A candidate of the contract module route, whose member bodies call comparisons of the
          -- registry, goes on to the route (`contractModuleRejection?`). A body with once reads
          -- is checked again with the closed terms read as statics, next to its ground statics:
          -- when that check rejects too, the body is rejected with its reason, the holes that
          -- the once reads leave. Otherwise it keeps a rejection when a step of K rejects it or
          -- when the once route does not take it (`onceRejection?`): the reason of the holes of
          -- that check that it leaves to the contract route, or this one when it leaves none.
          if contractModule?.isSome then
            contractModuleRejection? := some reason
          else
            if onceNames.isEmpty then
              -- A body that the call route may take goes on to K and the call route, which takes
              -- calls (and the join points after them) that leave holes in the search. A body
              -- whose module the joined module route with `f` of the line route may take
              -- (`JoinedModule.lineCandidate`) goes on to that route, after the call route when
              -- the call route may take it (`warmSelection?`); so does a body of the line route
              -- whose module has a member that reads ground statics or once cells, to the warm
              -- module route (`warmRejection?` when the call route may not take it, and only when
              -- the search with the tables leaves no hole in the module, `WarmModule.takesBodies`).
              let callsMay ← match compiled with
                | .ok evaluation => pure (closureHeader || (← candidate? evaluation).isSome)
                | .error _ => pure false
              let joinedMay ← JoinedModule.lineCandidate module headerNames searched.code
              let warmMay := match compiled with
                | .ok evaluation => selection.line && WarmModule.readsAny recording evaluation
                    ((Module.members? evaluation selection.index
                      (Module.callsItself evaluation selection.index)).getD [])
                | .error _ => false
              let warmTakes ← match compiled, module with
                | .ok evaluation, some (memberNames, bodies) =>
                    if warmMay && !callsMay && !joinedMay then
                      WarmModule.takesBodies recording evaluation (memberNames ++ headerNames)
                        (searched.code :: bodies)
                    else pure false
                | _, _ => pure false
              let taggedMay := match compiled with
                | .ok evaluation => selection.line &&
                    TaggedCall.candidate evaluation selection.index selection.code
                | .error _ => false
              -- The tagged call route tries the body only when the body is decided again with
              -- `runCases` (`runCasesSeen`); before that, the body keeps its rejection.
              if taggedMay && !runCases then runCasesSeen.set true
              let tagged := taggedMay && runCases
              unless callsMay || joinedMay || warmTakes || tagged do reject "G (residual)" reason
              if !callsMay then
                if joinedMay then joinedRejection? := some reason
                else if warmTakes && !tagged then warmRejection? := some reason
                else taggedRejection? := some reason
              else
                if compiled matches .ok _ && selection.line && (joinedMay || warmMay) then
                  warmSelection? := some selection
                holeRejection? := some reason
                selected? := some (.error { phase := "G (residual)", reason })
            else
              if let some onceReason :=
                  (← uncheckedHoleRejection? f selection module headerNames
                    (staticNames ++ onceNames) outside (applies := applies)) <|>
                  Counted.papRejection? compiled selection.index then
                reject "G (residual)" onceReason
              onceRejection? := some ((← uncheckedHoleRejection? f selection module headerNames
                (staticNames ++ onceNames) outside (contract := false)
                (applies := applies)).getD reason)
        else
          leftHoleReason? ← uncheckedHoleRejection? f searched module headerNames staticNames
            outside (contract := false) (reasonOnly := true) (applies := applies)
  return (selected?,
    { onceRejection?, contractModuleRejection?, holeRejection?, leftHoleReason?, joinedRejection?,
      warmRejection?, taggedRejection?, warmSelection?, warmFailure })

end CertiLean.Tactic.Certify.Verdict
