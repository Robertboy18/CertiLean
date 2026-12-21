/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.GroundValueWorld
import CertiLean.EndToEnd.Closing.GroundValueRuns
import CertiLean.Tactic.Certify.Verdict.Steps

/-!
# The claims `refines` of the ground and array routes

The definitions of this module are steps of the callee route of `certifyRecordedCostingWithRoots`
(`Tactic.Certify.Verdict`): each is the body of one branch of that decision that adds
`f.certified.refines` after `f.certified.body_ready`, and takes the values of the decision that it
reads as explicit parameters, in the order of their first use. They are meta code; they state no
theorem of their own: they add the declaration `f.certified.refines` that the decision documents,
and return its kernel cost and the reason why the route states no total.

The definitions: `groundRefines` (the ground route, at the ground statics of the body),
`arrayRefines` (the array route, at the externals of the `Array` table) and `natRefines` (the
array route with `nat`, at the externals of the table of the exported `Nat` runtime functions).
-/

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

/--
The branch of the ground route of `certifyRecordedCostingWithRoots`: adds `refines` (`refinesName`) of
the declaration `paramsE` of `f` at the ground statics `statics` (`staticsE`) of its body, read
from the evaluation `evaluation` of the recording `recording` (`recordE`, `recordName`), with the
header calls `headerCalls?`, and returns its kernel cost, the error of the claims at the initial
memory of the program when `refines` is the claim from every caller world that places the
statics (`groundFallback?`), and the reason why the ground route states no total.
-/
def groundRefines (evaluation : Evaluation) (statics : Array (Name × String))
    (headerCalls? : Option Statics.HeaderCalls) (ns : Name)
    (inputE entryReadyE calleeBodyE staticsE : Expr) (bodyReadyName : Name)
    (programE functionE paramsE codeE : Expr) (f refinesName : Name) (recordE : Expr)
    (recording : Recording) (code : Code Purity.impure) (recordName : Name) :
    DecisionM (KernelCost × Option String × String) := do
  -- The claim at the initial memory of the program with the values of the statics when their
  -- declarations denote strings (`Statics.strings?`) that the kernel checks
  -- (`Closing.Input.groundStringCheck`), first with the run of a body that reads one of them
  -- and returns it (`readReturn?`) proved; then with their constructor objects when their
  -- pointer globals point to flat constructor statics (`ToClight.flatConstructorStatics`)
  -- that the kernel checks; then, at other statics, with the string or the constructor object
  -- of each static, whose fields may be the addresses of other statics of the table, when the
  -- kernel checks them (`Closing.Input.groundValueCheck`), with the run of a cases body
  -- (`GroundValueConstructorInitialRuns`); then without the values when the kernel checks the
  -- pointer globals of the statics (`Closing.Input.groundReadCheck`), and otherwise from
  -- every caller world that places them, with the error of the third in `groundFallback?`.
  -- At a body with header calls, only the claim from every caller world that places the
  -- statics closes the calls of the header links (`Statics.refinesClaim`): the claims at the
  -- initial memory are stated at a body without header calls and at heap-valued statics
  -- (`Statics.heapValued`); a static that may hold a tagged scalar has the claim at source
  -- values (`StaticCallRefines`), and a static at a scalar type the claim at the signatures
  -- of the context of the declaration (`Statics.scalarValued`, `StaticCallRefinesAt`).
  let heap := Statics.heapValued evaluation.functions statics
  let scalar := Statics.scalarValued evaluation.functions statics
  let (initial, runsTied, stringsTied, constructorRuns, constructorsTied, valuesTied) ←
    if headerCalls?.isSome then
      pure (.error s!"the claims of the ground route at the initial memory of the program \
        are stated at a body without header calls; the body calls the header links \
        {ns ++ `links}", false, false, false, false, false)
    else if !heap then
      pure (.error s!"the claims of the ground route at the initial memory of the program \
        are stated at statics that hold heap pointers; a static of {ns ++ `statics} is an \
        ordinary constant whose IR type is not `object`", false, false, false, false, false)
    else do
      let (initialType, initialValue) ← Statics.initialClaim inputE entryReadyE calleeBodyE
        staticsE (mkConst bodyReadyName) programE functionE paramsE codeE statics
      let attempt (type value : Expr) (doc : String) : TermElabM (Except String KernelCost) :=
        tryCatchRuntimeEx (.ok <$> addTheorem refinesName type value doc)
          fun error => return .error ((← error.toMessageData.toString).take 600).toString
      let declarationsE ← mkAppM ``Array.toList #[mkApp
        (mkConst ``CertiLean.EmitC.Resolve.InternalizedDeclarations.declarations)
        (mkApp (mkConst ``CertiLean.EndToEnd.Recording.internalized) recordE)]
      let (stringAttempt, runsTied) ←
        match Statics.strings? recording.internalized.declarations statics with
        | some strings => do
          let runAttempt ← match readReturn? code with
            | some name =>
                if statics.any (·.1 == name) then do
                  let (type, value) ← Statics.runClaim inputE entryReadyE calleeBodyE staticsE
                    (mkConst bodyReadyName) programE declarationsE functionE paramsE codeE
                    statics
                    strings name
                  some <$> attempt type value
                    (Statics.runRefinesDoc ns f paramsE.constName! name)
                else pure none
            | none => pure none
          match runAttempt with
          | some (.ok kernel) => pure (some (.ok kernel), true)
          | _ => do
            let (type, value) ← Statics.stringClaim inputE entryReadyE calleeBodyE staticsE
              (mkConst bodyReadyName) programE declarationsE functionE paramsE codeE statics
              strings
            let stringKernel ←
              attempt type value (Statics.stringRefinesDoc ns f paramsE.constName!)
            pure (some stringKernel, false)
        | none => pure (none, false)
      let stringsTied := stringAttempt matches some (.ok _)
      let (constructorAttempt, constructorRuns) ←
        if !stringsTied &&
            EmitC.ToClight.flatConstructorStatics evaluation.unit.items statics.toList then do
          -- First with the constructor literals of the declarations of the statics
          -- (`Statics.constructorLiterals`) and the run of a cases body (`casesReturn?`).
          let runsAttempt ←
            if Statics.constructorLiterals recording.internalized.declarations statics then do
              let (type, value) ← Statics.constructorRunsClaim inputE entryReadyE calleeBodyE
                staticsE (mkConst bodyReadyName) programE declarationsE functionE paramsE codeE
                statics
              some <$> attempt type value (Statics.constructorRunsDoc ns f paramsE.constName!)
            else pure none
          match runsAttempt with
          | some (.ok kernel) => pure (some (.ok kernel), true)
          | _ => do
            let (type, value) ← Statics.constructorClaim inputE entryReadyE calleeBodyE staticsE
              (mkConst bodyReadyName) programE functionE paramsE codeE statics
            let constructorKernel ← attempt type value
              (Statics.constructorRefinesDoc ns f paramsE.constName!)
            pure (some constructorKernel, false)
        else pure (none, false)
      let constructorsTied := constructorAttempt matches some (.ok _)
      -- Then with the string of each string static (`Statics.strings?`) and the constructor
      -- object of each constructor static, whose fields are boxed scalars or the addresses of
      -- other statics of the table, from the initial source state with these objects, when the
      -- kernel checks them (`Closing.Input.groundValueCheck`).
      let valueAttempt ← if !stringsTied && constructorAttempt.isNone then do
          let strings := statics.toList.filterMap fun entry =>
            (Statics.strings? recording.internalized.declarations #[entry]).bind List.head?
          let stringsE := toExpr strings
          let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool)
            (mkConst ``Bool.true)
          let type := mkAppN (mkConst ``GroundValueConstructorInitialRuns)
            #[programE, declarationsE, staticsE, stringsE, functionE, paramsE, codeE]
          let value := mkAppN
            (mkConst ``Closing.Input.CalleeEntryReady.groundValueConstructorInitialRuns)
            (initialValue.getAppArgs ++ #[stringsE, checked])
          some <$> attempt type value s!"The Clight function `{ns ++ `function}` of the \
            program `{ns ++ `program}` refines the impure LCNF body `{ns ++ `code}` of the \
            declaration `{paramsE.constName!}` of `{f}` over the ground statics \
            `{staticsE.constName!}`, from the initial memory of the program and the initial \
            source state with the object of every static \
            (`EndToEnd.GroundValueConstructorInitialRuns`): the program has an initial memory in \
            which, for some source address of each static and some world at the frontier of \
            that memory that avoids the pointer globals of the statics, the statics are placed \
            (`GroundStatics.Placed`), their pointer globals are valid blocks, and the source \
            state `GroundStatics.initialSourceOf` of the objects of the statics is in \
            `AllocationStateRelation` with it; at the address of each static that state holds \
            the ground string object of the string that the declaration of the static in \
            `{ns ++ `record}` denotes (`EndToEnd.stringLiteral?`) or the constructor object of \
            the constructor static that the declaration denotes (`EndToEnd.constructorStatic?`), \
            whose fields are boxed scalars and the addresses of other statics of the table; \
            every source address below the frontier is the address of a static; the block of \
            each address represents the constructor object at it in that memory and at the end \
            of every Clight run from it (`EndToEnd.RunsKeepConstructorIn`); from that world, \
            that memory and that source state, every terminating run of the body entered with \
            arguments of the parameter types gives a Clight run of the function from argument \
            values related to them (`EndToEnd.GroundCallRefinesFrom`); and at a body that \
            selects an arm by the tag of a parameter and returns a static (`casesReturn?`), on \
            immediate arguments of the parameter types whose selecting argument has the tag of \
            that arm, the function returns the pointer to the block of the address of that \
            static, whose constructor object that block represents at the end of the run."
        else pure none
      let valuesTied := valueAttempt matches some (.ok _)
      let initial ← match stringAttempt, constructorAttempt, valueAttempt with
        | some (.ok kernel), _, _ | _, some (.ok kernel), _ | _, _, some (.ok kernel) =>
            pure (.ok kernel)
        | _, _, _ =>
            attempt initialType initialValue (Statics.initialRefinesDoc ns f paramsE.constName!)
      pure (initial, runsTied, stringsTied, constructorRuns, constructorsTied, valuesTied)
  let fallback? := match initial with
    | .error reason => some reason
    | .ok _ => none
  let kernel ← match initial with
    | .ok kernel => pure kernel
    | .error _ =>
        let (type, value) ← Statics.refinesClaim inputE entryReadyE calleeBodyE staticsE
          (mkConst bodyReadyName) programE functionE paramsE codeE heap headerCalls? scalar
        inPhase "I (instantiation)" <|
          addTheorem refinesName type value
            (Statics.refinesDoc ns f paramsE.constName! heap headerCalls?.isSome scalar)
  let reason := if runsTied then
      s!"the ground route states no total; {refinesName} holds at the initial memory of the \
        program, from the source state that holds at the address of each static the ground \
        string object of the String that its declaration in {recordName} denotes, whose bytes \
        the initial memory holds at the block of that address, for every argument of the \
        parameter types and all Clight argument values related to it and cast to the \
        parameter types: the function returns a value related to the address of the static \
        that its body reads and returns"
    else if stringsTied then
      s!"the ground route states no total; {refinesName} holds at the initial memory of the \
        program, from every source state in AllocationStateRelation with the initial world, \
        one of which holds at the address of each static the ground string object of the \
        String that its declaration in {recordName} denotes, whose bytes the initial memory \
        holds at the block of that address"
    else if constructorRuns then
      s!"the ground route states no total; {refinesName} holds at the initial memory of the \
        program, from the source state that holds at the address of each static the uncounted \
        constructor object of the tag and the boxed payloads of the constructor that its \
        declaration in {recordName} returns, which represents it in the initial memory at the \
        block of that address, and on immediate arguments of the parameter types whose \
        selecting argument has the tag of an arm that reads a static and returns it, the \
        function returns the pointer to the block of the address of that static"
    else if constructorsTied then
      s!"the ground route states no total; {refinesName} holds at the initial memory of the \
        program, from every source state in AllocationStateRelation with the initial world, \
        one of which holds at the address of each static the uncounted constructor object \
        with the tag and the boxed object fields of the constructor static (const \
        lean_ctor_object, m_rc = 0, m_cs_sz) that its pointer global points to, which \
        represents it in the initial memory at the block of that address"
    else if valuesTied then
      s!"the ground route states no total; {refinesName} holds at the initial memory of the \
        program, from the source state that holds at the address of each static the ground \
        string object of the String or the uncounted constructor object of the constructor \
        static that its declaration in {recordName} denotes, whose fields are boxed scalars or \
        the addresses of other statics of the table, and which the initial memory represents \
        at the block of that address"
    else if fallback?.isNone then
      s!"the ground route states no total; {refinesName} holds at the initial memory of the \
        program, from every source state in AllocationStateRelation with the initial world, \
        one of which holds an uncounted object at the address of each static"
    else
      s!"the ground route states no total; {refinesName} has the premise that the caller \
        world places the ground statics {staticsE.constName!} \
        ({if heap then "GroundStatics.Placed" else if scalar then "StaticValues.PlacedAt"
          else "StaticValues.Placed"})"
  return (kernel, fallback?, reason)

/--
The branch of the array route of `certifyRecordedCostingWithRoots`: adds `refines` (`refinesName`) of
the declaration `paramsE` of `f` at the externals `externalsE` of the `Array` table in the program
`programE` (`ArrayCallees.Externals` from the mask `namesNodupE`), with the counts when
`arrayCounted` holds and at the inline-closure header when `arrayHeader` holds, and returns its
kernel cost and the reason why the array route states no total. At header rows (`links?`: the
links and the proof that each is a `Header.ExternLink`) `body_ready` is over the linked function
map and the claim is that of `Closing.Input.CalleeEntryReady.arrayCallRefines_linked` (or
`countedArrayCallRefines_linked`), with the kernel's check that the links name no operation of the
table. When `body_ready`
(`bodyReadyName`) is certified at the ground statics `f.certified.statics` (`arrayAttempt`), the
claim is at every source address of a table that passes the kernel's check
`Closing.Input.groundTableCheck` (`ArrayGroundCallRefines`,
`Closing.Input.CalleeEntryReady.arrayGroundCallRefines`), and otherwise at every source value at
the signatures of the context of the declaration (`ArrayStaticCallRefines`,
`Closing.Input.CalleeEntryReady.arrayStaticCallRefines`), with the kernel's check
`Closing.Input.staticTableCheck` and the decided proof that no static has the name of an
operation. At ground statics `statics` (each name with its C name) whose declarations in the
recording `recording` (`recordE`) denote strings (`Statics.strings?`), the claim is first the one
at the initial memory of the program with the values of the statics
(`ArrayGroundStringInitialRefines`,
`Closing.Input.CalleeEntryReady.arrayGroundStringInitialRefines`), with the kernel's checks
`Closing.Input.groundReadCheck` and `Closing.Input.groundStringCheck`, and from it the claim from
that memory and the initial source state, with no premise about the caller world
(`ArrayGroundStringInitialRuns`,
`ArrayGroundStringInitialRefines.initialRuns`). At ground statics of which some declaration denotes
no string, the claim is first the one from the initial memory and the initial source state of the
world where each static holds its string or its constructor object (`ArrayGroundValueInitialRuns`,
`Closing.Input.groundValueInitialRuns_of_refines` applied to the claim at every source address),
with the strings of the statics whose declarations denote one (`Statics.strings?` of each static)
and the kernel's checks `Closing.Input.groundReadCheck` and `Closing.Input.groundValueCheck`. When
the kernel rejects them, the claim at every source address.
-/
def arrayRefines (code : Lean.Compiler.LCNF.Code .impure) (paramsE : Expr) (arrayCounted arrayHeader : Bool)
    (inputE entryReadyE calleeBodyE programE namesNodupE externalsE : Expr) (bodyReadyName : Name)
    (refinesName : Name) (functionE codeE : Expr) (ns f : Name) (statics : Array (Name × String))
    (recordE : Expr) (recording : Recording) (links? : Option (Expr × Expr) := none) :
    DecisionM (KernelCost × String) := do
  let lineE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  -- At ground statics: the table that `body_ready` is certified at (`arrayAttempt`).
  let readyBody := (← getConstInfo bodyReadyName).type.consumeMData.getForallBody.consumeMData
  let drops := readyBody.isAppOf ``CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith
  let staticsE? := if readyBody.isAppOf ``CompCert.V318.Concrete.Runtime.CalleeBodyReadyAt then
      readyBody.getAppArgs.pop.back?.filter (·.consumeMData.isConst)
    else none
  let ground ← if let some staticsE := staticsE? then
      Body.kernelTrue (mkApp2 (mkConst ``Closing.Input.groundTableCheck) inputE staticsE)
    else pure false
  -- Keep the original statement when increments need no additional room.
  let funded := drops && (arrayHeader || CompCert.V318.Concrete.Runtime.readDropRoom code != 0)
  let claimName := if drops && arrayHeader then ``HeaderReadDropCallRefines
    else if funded then ``ReadDropRoomCallRefines
    else if drops then ``ReadDropCallRefines
    else if staticsE?.isNone then ArrayHeader.claimName arrayCounted arrayHeader
    else if ground then ``ArrayGroundCallRefines else ``ArrayStaticCallRefines
  let claimText := s!"`{claimName.replacePrefix `CertiLean .anonymous}`"
  let kernel ← inPhase "I (instantiation)" do
    let names ← mkAppM ``List.map
      #[mkConst ``Source.Model.ArrayOp.name, mkConst ``Source.Model.ArrayOp.all]
    let notArray ← mkDecideProof (mkNot (← mkAppM ``Membership.mem
      #[names, ← mkProjection paramsE `name]))
    if drops then
      let unchanged ← mkEqRefl (toExpr false)
      let idsE ← if arrayHeader then
          mkProjection (mkConst ``CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers)
            `projection
        else pure (mkConst ``dispatcherIds)
      let room := if funded then " and count headroom for increments before releases" else ""
      let proof := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.readDropCallRefinesWith)
        #[inputE, entryReadyE, calleeBodyE, namesNodupE, externalsE, notArray,
          idsE, mkConst bodyReadyName, toExpr funded, toExpr true, toExpr (code.size + 1), lineE, unchanged]
      return ← addTheorem refinesName
        (mkAppN (mkConst claimName) #[programE, functionE, paramsE, codeE]) proof
        s!"Every terminating run of `{f}` with typed arguments and release-ready roots{room} has a matching Clight call under the count and payload header invariants."
    let excludedE := mkApp (mkConst ``List.nil [0]) (mkConst ``Lean.Name)
    let notOwnedE := mkApp2 (mkConst ``ArrayCall.not_ownedDefined) programE
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false))
    if let some staticsE := staticsE? then
      let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
      let entryType ← mkAppM ``Prod #[mkConst ``Name, mkConst ``CompCert.V318.Clight.Ident]
      let apartType ← withLocalDeclD `entry entryType fun entry => do
        mkForallFVars #[entry] (← mkArrow (← mkAppM ``Membership.mem #[staticsE, entry])
          (mkNot (← mkAppM ``Membership.mem #[names, ← mkAppM ``Prod.fst #[entry]])))
      let apart ← mkDecideProof apartType
      let declarationsE ← mkAppM ``Array.toList #[mkApp
        (mkConst ``CertiLean.EmitC.Resolve.InternalizedDeclarations.declarations)
        (mkApp (mkConst ``CertiLean.EndToEnd.Recording.internalized) recordE)]
      let tableE := mkApp2 (mkConst ``Eq.refl [Level.one])
        (mkApp (mkConst ``List [.zero]) entryType) staticsE
      let strings? := Statics.strings? recording.internalized.declarations statics
      -- At ground string statics: the claim at the initial memory of the program with the values
      -- of the statics, when the kernel passes the checks of their pointer globals and strings.
      if ground then
        if let some strings := strings? then
          let stringsE := toExpr strings
          let type := mkAppN (mkConst ``ArrayGroundStringInitialRuns)
            #[programE, declarationsE, staticsE, stringsE, functionE, paramsE, codeE]
          let refines := mkAppN
            (mkConst ``Closing.Input.CalleeEntryReady.arrayGroundStringInitialRefines)
            #[inputE, entryReadyE, calleeBodyE, namesNodupE, externalsE, notArray, staticsE,
              checked, apart, mkConst bodyReadyName, excludedE, lineE, notOwnedE,
              toExpr statics.toList, tableE, checked, stringsE, checked]
          let value := mkAppN (mkConst ``ArrayGroundStringInitialRefines.initialRuns)
            #[programE, declarationsE, staticsE, stringsE, functionE, paramsE, codeE, refines]
          let initial ← tryCatchRuntimeEx (some <$> addTheorem refinesName type value
            s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` \
              refines the impure LCNF body `{ns ++ `code}` of the declaration \
              `{paramsE.constName!}` of `{f}` at the source model with the `Array` calls over \
              the ground statics `{staticsE.constName!}`, from the initial memory of the \
              program and the initial source state with the value of every static \
              (`EndToEnd.ArrayGroundStringInitialRuns`): the program has an initial memory in \
              which, for some source address of each static and some world at the frontier of \
              that memory that avoids the pointer globals of the statics, the statics are placed \
              (`GroundStatics.Placed`), their pointer globals are valid blocks, and the source \
              state `GroundStatics.initialSource` of the world is in `AllocationStateRelation` \
              with it; at the address of each static that state holds the ground string object \
              of the string that the declaration of the static in `{ns ++ `record}` denotes \
              (`EndToEnd.stringLiteral?`), and the block of that address holds the bytes \
              `StringObject.bytes` of a ground string object with that string, in that memory and \
              at the end of every Clight run from it over a runtime whose external calls \
              preserve the read-only blocks (`EndToEnd.RunsKeepBytes`); every source address \
              below the frontier is the address of a static; and from that world, that memory \
              and that source state (`EndToEnd.ArrayGroundCallRefinesFrom`), at every ghost, \
              every terminating run of the body entered with arguments of the parameter types \
              is a run, under the tie `RouteTie (StringsDefined _)` at its end, of the \
              function in `clightModel {ns ++ `program} (EndToEnd.arrayRuntime \
              {ns ++ `program} ghost)`, whose result has the generated type of the \
              declaration's result type. The source steps of the operations restrict the runs \
              the claim covers (`Source.Model.ArrayOp.Step`), as for `ArrayCallRefines`.")
            fun _ => pure none
          if let some kernel := initial then
            return kernel
      let (valueType, table, theoremName) := if ground then
          (mkConst ``CompCert.V318.Concrete.Runtime.SourceAddress,
            ``CompCert.V318.Concrete.Runtime.GroundStatics.mk,
            ``Closing.Input.CalleeEntryReady.arrayGroundCallRefines)
        else
          (mkConst ``CompCert.V318.Concrete.Runtime.SourceValue,
            ``CompCert.V318.Concrete.Runtime.StaticValues.mk,
            ``Closing.Input.CalleeEntryReady.arrayStaticCallRefines)
      let (type, valueE) ← withLocalDeclD `value (← mkArrow (mkConst ``Name) valueType)
        fun value => do
          let statics := mkApp2 (mkConst table) staticsE value
          let type := if ground then
              mkAppN (mkConst claimName) #[programE, statics, functionE, paramsE, codeE]
            else
              mkAppN (mkConst claimName) #[programE,
                mkApp (mkConst ``Closing.Input.directContext) inputE, statics, functionE,
                paramsE, codeE]
          let proof := mkAppN (mkConst theoremName)
            #[inputE, entryReadyE, calleeBodyE, namesNodupE, externalsE, notArray, staticsE,
              checked, apart, mkConst bodyReadyName, excludedE, lineE, notOwnedE, value]
          return (← mkForallFVars #[value] type, ← mkLambdaFVars #[value] proof)
      -- At ground statics of strings and constructor objects: the claim from the initial memory,
      -- when the kernel passes the checks of their pointer globals and of their values.
      if ground && strings?.isNone then
        let strings := statics.toList.filterMap fun entry =>
          (Statics.strings? recording.internalized.declarations #[entry]).bind List.head?
        let stringsE := toExpr strings
        let initialType := mkAppN (mkConst ``ArrayGroundValueInitialRuns)
          #[programE, declarationsE, staticsE, stringsE, functionE, paramsE, codeE]
        let initialValue := mkAppN (mkConst ``Closing.Input.groundValueInitialRuns_of_refines)
          #[inputE, staticsE, toExpr statics.toList, tableE, checked, stringsE, checked, functionE,
            paramsE, codeE, valueE]
        let initial ← tryCatchRuntimeEx (some <$> addTheorem refinesName initialType initialValue
          s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
            the impure LCNF body `{ns ++ `code}` of the declaration `{paramsE.constName!}` of \
            `{f}` at the source model with the `Array` calls over the ground statics \
            `{staticsE.constName!}`, from the initial memory of the program and the initial \
            source state with the object of every static \
            (`EndToEnd.ArrayGroundValueInitialRuns`): the program has an initial memory in which, \
            for some source address of each static and some world at the frontier of that \
            memory that avoids the pointer globals of the statics, the statics are placed \
            (`GroundStatics.Placed`), their pointer globals are valid blocks, and the source \
            state `GroundStatics.initialSourceOf` of the objects of the statics is in \
            `AllocationStateRelation` with it; at the address of each static that state holds \
            the ground string object of the string that the declaration of the static in \
            `{ns ++ `record}` denotes (`EndToEnd.stringLiteral?`), whose block holds the bytes of \
            a ground string object with that string in that memory and at the end of every Clight \
            run from it (`EndToEnd.RunsKeepBytes`), or the constructor object of the constructor \
            static that the declaration denotes (`EndToEnd.constructorStatic?`), whose fields are \
            boxed scalars and the addresses of other statics of the table; every source \
            address below the frontier is the address of a static; and from that world, that \
            memory and that source state (`EndToEnd.ArrayGroundCallRefinesFrom`), at every \
            ghost, every terminating run of the body entered with arguments of the parameter \
            types is a run, under the tie `RouteTie (StringsDefined _)` at its end, of the \
            function in `clightModel {ns ++ `program} (EndToEnd.arrayRuntime \
            {ns ++ `program} ghost)`, whose result has the generated type of the declaration's \
            result type. The source steps of the operations restrict the runs the claim covers \
            (`Source.Model.ArrayOp.Step`), as for `ArrayCallRefines`.")
          fun _ => pure none
        if let some kernel := initial then
          return kernel
      return ← addTheorem refinesName type valueE
        s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
          the impure LCNF body `{ns ++ `code}` of the declaration `{paramsE.constName!}` of \
          `{f}` at the source model with the `Array` calls under the array tie over the \
          ground statics `{staticsE.constName!}` ({claimText}): at every ghost and every \
          source {if ground then "address" else "value"} of each static, in the model of the \
          top-half primitives whose calls of the statics {if ground then "read their static \
            objects" else "return their values"}, with the calls of the `Array` table and \
          whose calls of the declaration run its body, every terminating run of the body \
          entered with arguments of the parameter types is a `ClightCallRunAtWarm (RouteTie \
          (StringsDefined _))` of the function in `clightModel {ns ++ `program} \
          (EndToEnd.arrayRuntime {ns ++ `program} ghost)`, from the caller worlds that place \
          the statics ({if ground then "`GroundStatics.Placed`" else "`StaticValues.PlacedAt` \
            at the signatures of the context of the declaration"}), whose result has the \
          generated type of the declaration's result type. The definitions of the program \
          at the C names of the operations are the externals of the table \
          (`ArrayCallees.Externals`, by kernel reduction), and the table of the statics \
          passes {if ground then "`Closing.Input.groundTableCheck`"
            else "`Closing.Input.staticTableCheck`"} and has no name of an operation. The \
          source steps of the operations restrict the runs the claim covers \
          (`Source.Model.ArrayOp.Step`), as for `ArrayCallRefines`."
    -- At the inline-closure header: `CalleeEntryReady.arrayCallRunAt` at every ghost.
    let valueE ← if arrayHeader then
        ArrayHeader.claimProof inputE entryReadyE calleeBodyE programE namesNodupE externalsE
          notArray (mkConst bodyReadyName) excludedE lineE notOwnedE arrayCounted
      else if let some (linksE, linkedE) := links? then
        -- At header rows: over the function map linked with them, which names no operation.
        pure (mkAppN (mkConst (if arrayCounted then
            ``Closing.Input.CalleeEntryReady.countedArrayCallRefines_linked
          else ``Closing.Input.CalleeEntryReady.arrayCallRefines_linked))
          (#[inputE, entryReadyE, calleeBodyE, linksE, linkedE, lineE, namesNodupE, externalsE,
            notArray, mkConst bodyReadyName, excludedE, lineE] ++
            if arrayCounted then #[] else #[notOwnedE]))
      else
        pure (mkAppN (mkConst (if arrayCounted then
            ``Closing.Input.CalleeEntryReady.countedArrayCallRefines
          else ``Closing.Input.CalleeEntryReady.arrayCallRefines))
          (#[inputE, entryReadyE, calleeBodyE, namesNodupE, externalsE, notArray,
            mkConst bodyReadyName, excludedE, lineE] ++
            if arrayCounted then #[] else #[notOwnedE]))
    addTheorem refinesName
      (mkAppN (mkConst claimName) #[programE, functionE, paramsE, codeE]) valueE
      s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
        the impure LCNF body `{ns ++ `code}` of the declaration `{paramsE.constName!}` of \
        `{f}` at the source model with the `Array` calls under the array tie \
        {if arrayCounted then s!"and the counts ({claimText})"
          else s!"({claimText})"}: at every ghost, in the model of the top-half \
        primitives with the calls of the `Array` table whose calls of the declaration run \
        its body, every terminating run of the body entered with arguments of the \
        parameter types is a `ClightCallRunAt ({if arrayCounted then "GatedCountedTie True"
          else "GatedRouteTie"} (StringsDefined _) (ThunksDefined _))` of the \
        function in \
        `clightModel {ns ++ `program} (EndToEnd.{if arrayHeader then "headerArrayRuntime"
          else "arrayRuntime"} {ns ++ `program} ghost)` \
        whose result has the generated type of the declaration's result type. The \
        definitions of the program at the C names of the operations are the externals of \
        the table (`ArrayCallees.Externals`, by kernel reduction). The array tie \
        (`ArrayCall.ArrayTie`) is a premise on the caller world, the string tie \
        (`StringCall.StringTie`) only when the program defines a `String` or `Thunk` extern of \
        the table (`ArrayCall.StringsDefined`) and the thunk tie (`ThunkCall.ThunkTie`) only \
        when it defines `lean_thunk_get_own` \
        (`ArrayCall.ThunksDefined`){if arrayCounted then ", and the heap encodes its \
          counts (`CountsReady 0`)" else ""}.{if links?.isSome then s!" The body is certified \
          over the function map linked with the header rows `{ns ++ `links}` \
          (`Header.ExternLink`), which name no operation of the table." else ""} Distinct from \
        them, the \
        source steps of the operations restrict the runs the claim covers \
        (`Source.Model.ArrayOp.Step`): `Array.push` steps only in place, on an array object \
        with the single-threaded count one and `size < capacity`; a push on a shared or full \
        array, which copies or grows it in C, has no source step, so the claim says nothing \
        about the runs that reach one; `Array.replicate` steps on a boxed scalar size and a \
        boxed scalar element, or on a heap element at 1 to 65,537 copies, which it \
        increments once less than the size; a call with no copies of a heap element, which \
        releases it in C, has no source step."
  if drops then
    return (kernel, s!"{refinesName} covers terminating runs with release-ready arguments")
  let initial := (← getConstInfo refinesName).type.isAppOf ``ArrayGroundStringInitialRuns
  return (kernel, s!"the array route{if arrayHeader then " at the inline-closure header"
    else ""} states no total; {refinesName} holds at the \
    source model with the `Array` calls under the array tie {if arrayCounted then
      s!"and the counts ({claimText})"
      else if let (some staticsE, true) := (staticsE?, initial) then
        s!"(`EndToEnd.ArrayGroundStringInitialRuns`) from the initial memory of the program, \
          whose world places the ground statics {staticsE.constName!} and whose source state \
          holds at the address of each static the ground string object of the String that its \
          declaration denotes"
      else if let some staticsE := staticsE? then
        s!"({claimText}), with the premise that the caller world places the ground statics \
          {staticsE.constName!} ({if ground then "GroundStatics.Placed"
            else "StaticValues.PlacedAt"})"
      else s!"({claimText})"}, \
    whose `Array.push` steps only in place (count one, size < capacity)\
    {← Verdict.replicateNote externalsE}{← Verdict.popNote externalsE}\
    {← Verdict.swapNote externalsE}{← Verdict.thunkGetNote externalsE}")

/--
The branch of the array route with `nat` of `certifyRecordedCostingWithRoots` at the reads of a byte
array: adds `refines` (`refinesName`) of the declaration `paramsE` of `f` at the externals
`externalsE` of the reads in the program `programE` (`ByteArrayCall.Externals`), whose definition
names are distinct (`namesNodupE`), by `Closing.Input.CalleeEntryReady.byteArrayCallRefines`, with
the name of the declaration outside the reads by `decide`, and returns its kernel cost and the
reason why the route states no total.
-/
def byteArrayRefines (paramsE : Expr)
    (inputE entryReadyE calleeBodyE programE namesNodupE externalsE : Expr)
    (bodyReadyName refinesName : Name) (functionE codeE : Expr) (ns f : Name) :
    DecisionM (KernelCost × String) := do
  let lineE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let kernel ← inPhase "I (instantiation)" do
    let names ← mkAppM ``List.map
      #[mkConst ``Source.Model.ByteArrayOp.name, mkConst ``Source.Model.ByteArrayOp.all]
    let notByteArray ← mkDecideProof (mkNot (← mkAppM ``Membership.mem
      #[names, ← mkProjection paramsE `name]))
    let excludedE := mkApp (mkConst ``List.nil [0]) (mkConst ``Lean.Name)
    addTheorem refinesName
      (mkAppN (mkConst ``EndToEnd.ByteArrayCallRefines) #[programE, functionE, paramsE, codeE])
      (mkAppN (mkConst ``Closing.Input.CalleeEntryReady.byteArrayCallRefines)
        #[inputE, entryReadyE, calleeBodyE, namesNodupE, externalsE, notByteArray,
          mkConst bodyReadyName, excludedE, lineE])
      s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
        the impure LCNF body `{ns ++ `code}` of the declaration `{paramsE.constName!}` of \
        `{f}` at the source model with the reads of a byte array (`ByteArrayCallRefines`): at \
        every ghost of the route and every entry world, in the model of the top-half primitives \
        with the calls of `ByteArray.size`, `ByteArray.get`, `ByteArray.validateUTF8`, \
        `ByteArray.decEq` and `ByteArray.decidableLT` whose calls of the declaration \
        run its body, every terminating run of the body entered with arguments of the \
        parameter types is a `ClightCallRunAt` of the function under the MPZ tie and the byte \
        array tie in `clightModel {ns ++ `program} (EndToEnd.byteArrayCallRuntime \
        {ns ++ `program} ghost)` whose result has the generated type of the declaration's \
        result type. The definitions of the program at `lean_byte_array_size`, \
        `lean_byte_array_fget`, `lean_string_validate_utf8`, `lean_sarray_dec_eq` and \
        `lean_byte_array_dec_lt` are none or their external functions \
        (`ByteArrayCall.Externals`, by kernel reduction)."
  return (kernel, s!"the array route with the reads of a byte array states no total; \
    {refinesName} holds at the source model with the reads under the MPZ tie and the byte array \
    tie (`ByteArrayCallRefines`)")

/--
The branch of the array route with `nat` of `certifyRecordedCostingWithRoots`: adds `refines`
(`refinesName`) of the declaration `paramsE` of `f` at the externals `externalsE` of the table of
the exported `Nat` runtime functions in the program `programE` (`NatExternal.Externals`,
`natExternals`), whose definition names are distinct (`namesNodupE`), by
`Closing.Input.CalleeEntryReady.natCallRefines`, and returns its kernel cost and the reason why the
route states no total. At the externals of the reads of a byte array (`ByteArrayCall.Externals`,
a case split on `Source.Model.ByteArrayOp`), `refines` is `ByteArrayCallRefines` by
`Closing.Input.CalleeEntryReady.byteArrayCallRefines` (`byteArrayRefines`).
-/
def natRefines (paramsE : Expr)
    (inputE entryReadyE calleeBodyE programE namesNodupE externalsE : Expr)
    (bodyReadyName refinesName : Name) (functionE codeE : Expr) (ns f : Name) :
    DecisionM (KernelCost × String) := do
  if externalsE.isLambda && externalsE.bindingDomain!.isConstOf ``Source.Model.ByteArrayOp then
    return ← byteArrayRefines paramsE inputE entryReadyE calleeBodyE programE namesNodupE
      externalsE bodyReadyName refinesName functionE codeE ns f
  let lineE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let kernel ← inPhase "I (instantiation)" do
    let names ← mkAppM ``List.map
      #[mkConst ``Source.Model.NatCallOp.name, mkConst ``Source.Model.NatCallOp.all]
    let notNat ← mkDecideProof (mkNot (← mkAppM ``Membership.mem
      #[names, ← mkProjection paramsE `name]))
    let excludedE := mkApp (mkConst ``List.nil [0]) (mkConst ``Lean.Name)
    addTheorem refinesName
      (mkAppN (mkConst ``EndToEnd.NatCallRefines) #[programE, functionE, paramsE, codeE])
      (mkAppN (mkConst ``Closing.Input.CalleeEntryReady.natCallRefines)
        #[inputE, entryReadyE, calleeBodyE, namesNodupE, externalsE, notNat,
          mkConst bodyReadyName, excludedE, lineE])
      s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
        the impure LCNF body `{ns ++ `code}` of the declaration `{paramsE.constName!}` of \
        `{f}` at the source model with the calls of the table of the exported `Nat` runtime \
        functions (`NatCallRefines`): at every ghost of the route and every entry world, in \
        the model of the top-half primitives with the calls of the table whose calls of the \
        declaration run its body, every terminating run of the body entered with arguments \
        of the parameter types is a `ClightCallRunAt (MpzTied ghost entry)` of the function \
        in `clightModel {ns ++ `program} (EndToEnd.natCallRuntime {ns ++ `program} ghost)` \
        whose result has the generated type of the declaration's result type. The \
        definitions of the program at the C names of the operations are the externals of \
        the table (`NatExternal.Externals`, by kernel reduction)."
  return (kernel, s!"the array route with the calls of the exported `Nat` runtime functions \
    states no total; {refinesName} holds at the source model with the calls of the table \
    under the MPZ tie (`NatCallRefines`)")

end CertiLean.Tactic.Certify.Verdict
