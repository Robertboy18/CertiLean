/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Tactic.Certify.Debug.PrintBuild
public import CertiLeanCertify.Claim.Commands
public import CertiLeanCertify.Claim.Generalize
public import CertiLeanCertify.ClosureSection
public import CertiLeanCertify.LinkedPass
public import CertiLeanCertify.Preparation
public import CertiLeanCertify.Registration
public import CertiLeanCertify.TrustedBase

/-!
# Certifying one declaration

Record the compiler output in a controlled environment, check the C bridge
and run the applicable proof procedures. A closure section is checked against
the entire recording before its proof can be used. `decideFunction` also
checks a supplied certificate against the one that was generated.
-/

public meta section

open Lean Elab
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

namespace CertiLeanCertify

/-- Keep ordinary imports open, but link a forward declaration which
names the C definition of a member of this very file. The usual linker
checks uniqueness, both signatures, borrowing and erased parameters. -/
private def localExports (env : Environment) (decls : Array (Compiler.LCNF.Decl .impure)) :
    Option NameSet := Id.run do
  let mut symbols : NameSet := {}
  for d in decls do
    if let some symbol := getExportNameFor? env d.name then
      symbols := symbols.insert symbol
  if symbols.isEmpty then return some {}
  let scan : StateM NameSet Unit := do
    for d in decls do
      let .code code := d.value | continue
      code.forM fun node => do
        let .let binding _ := node | return
        let .fap name _ := binding.value | return
        let some symbol := getExternNameFor env `c name | return
        if symbols.contains (.mkSimple symbol) then modify (·.insert name)
  return some (scan.run {}).2

/-- An initializer-only helper may introduce a new runtime table in the program and
add a memory premise to the original reader. Require the same members, switches and
tag checks on the two recordings before attempting the larger certificate. -/
private def keepsReader (f : Name) (cut full : Recording) : Bool := Id.run do
  let .ok evaluation := evaluate Config.lp64InlineClosure full | return false
  unless ContractModule.initializerTablesFit full evaluation do return false
  let .ok previous := evaluate Config.lp64InlineClosure cut | return false
  let .ok smaller := CountedRoute.candidate f cut previous | return false
  let .ok larger := CountedRoute.candidate f full evaluation | return false
  let shape (evaluation : Evaluation) (members : List Nat) :=
    let declarations := CountedRoute.declarationsOf evaluation members
    let bodies := CertiLean.bodiesOf declarations
    (declarations.map (·.name), CountedRoute.needsOf evaluation bodies,
      CountedRoute.takesTables bodies, CountedRoute.takesDefaults declarations)
  unless shape previous smaller == shape evaluation larger do return false
  -- The same checks as `CountedRoute.fills`, reusing the evaluation and the member indices.
  let reads := CountedRoute.readsOf full evaluation larger
  if reads.isEmpty then return false
  let .ok (units, _) := CountedRoute.fillable full evaluation larger reads | return false
  return !units.isEmpty

/-- Re-elaboration can shift a private macro scope onto the number of a
different helper from the same declaration. Require an exact, unique copy
of the re-elaborated definition under a sibling scope in the imported module,
and compare all dependencies. No imported name is redirected. -/
private def scopedCopy? (source controlled destination : Environment) (name : Name) :
    Option Name := do
  guard (isPrivateName name && name.hasMacroScopes)
  let .num baseName _ := name | none
  let module ← destination.getModuleIdxFor? name
  guard (destination.header.moduleNames[module.toNat]! == source.header.mainModule)
  let actual@(.defnInfo defn) ← source.constants.map₂.find? name | none
  guard (defn.safety == .safe && (certificateOwner? name).isNone)
  guard (sameConstant actual (← controlled.constants.map₂.find? name))
  let used := actual.getUsedConstantsAsSet.toList
  let .ok compared := originDisagreement source destination (fun _ => false) used {} | none
  guard (!compared.contains name)
  let copies := destination.header.moduleData[module.toNat]!.constNames.filter fun candidate =>
    candidate != name && candidate.getPrefix == baseName && candidate.hasMacroScopes &&
      candidate.eraseMacroScopes == name.eraseMacroScopes &&
      (destination.find? candidate).any (sameConstant actual)
  let #[copy] := copies | none
  return copy

/-- This fallback is for a proof about the recorded program alone. Reject a proof
if any of its new declarations names the conflicting definition as a Lean constant. -/
private def mentions (before after : Environment) (name : Name) : Bool :=
  after.constants.map₂.foldl (init := false) fun found key info =>
    found || (!before.contains key && info.getUsedConstantsAsSet.contains name)

/--
The verdict for the function `name` of the module elaborated in `moduleEnv`: for an `@[extern]`
function, that of the header route (`headerVerdict?`); otherwise
from the record phase in the environment of certify's compilation of the module
(`Provenance.controlled`), the bridge phase, `constructorCounts`, `optionParameter` and
`noTotalReason?` in `moduleEnv`, and
the other phases in the certifying environment `certifying`, which `run` imports before the
module elaborates (`certifyingEnvironment`; `none` is an error: certify never imports it after the
module's code has run). Not certified, in phase R, when certify's compilation
gives no recording of `name` and `moduleEnv` gives one (`ControlledCompilation.failure`), when an
impure LCNF declaration of the recording is that of an imported constant or, under the name of a
constant of the module, is not the compilation of its definition (`Provenance.rejection?`), and
when one is not the module's
(`moduleDifference?`). Not certified when `name` depends on a constant
of the module other than `name` that the certifying environment lacks and that is named like a
certificate (`certificateOwner?`): a copy would take the name of a certificate that certify
generates, or when the certifying environment has a constant whose name without a private prefix is
that of a constant it would copy (`privateHomonym?`). The names of the constants of the module it
copies are added to `copied`, and `name` is added to `adapted` when the bridge phase compares its
recording with the adapted text (`Recording.isCut`). The last counted pass can instead certify
a closure section. The bridge checks the original recording and every retained C item, and compares
the section with the interpreted constant (`ClosureSection.check`). Only the header route certifies before the
bridge phase (`BridgeComparison.header`). When the kernel does not accept the copy, its error is the reason the result gives for
no `name.certified.total` of a certified `name` (unless `noTotalReason?` gives one), or is added to
the reason of the rejection. A rejection in `G (residual)` with the residual open when the module
holds a proof of `name.certified.residual` (`moduleResidualProof?`) is followed by a second
certification from the same environment that closes the residual with that proof
(`closeWithModuleProof`, `copyProofDependencies`), whose result is the verdict. Both run at the
stage `stage` of the last passes (`certifyRecordedWithMembers`); at `.passes` the certification is
the passes alone, with that proof when the module has one. At `.whole` the passes of the first
certification would run before the second, so certify decides at `.old` and, after the whole old
verdict rejected `name`, at `.passes` (`decideLast`). The recording keeps the initializers of closed
terms up to `limit` declarations. The decision ends in phase R when `worthwhile` does not hold of
it, which costs no proof. The result carries the certifying environment with the declarations added.
-/
def generateVerdict (context : Context) (moduleEnv : Environment) (provenance : Provenance)
    (certifying : Option Environment) (copied : IO.Ref NameSet) (adapted : IO.Ref NameSet)
    (name : Name) (linking : Option (IO.Ref LinkReport × Environment × Option Name) := none)
    (stage : Verdict.Last.Stage) (limit : Nat := Once.maxDeclarations)
    (worthwhile : Name → Recording → Bool := fun _ _ => true)
    (section? : Option (IO.Ref Bool) := none) (exportsOnly := false)
    (caller? : Option (IO.Ref LinkReport) := none) :
    IO (Verdict × Option Environment) := do
  if let some verdict ← headerVerdict? context moduleEnv certifying name then return verdict
  let start ← Mark.now
  let code ← match matchingCodeName moduleEnv provenance.controlled.env name with
    | .ok code => pure code
    | .error reason => return (.rejected { phase := "R (record)", reason }, certifying)
  -- A registered slot has no standalone function body. Link its
  -- initialization action and check both declarations in a single file.
  let action? ← if name == code && (Registration.selected? moduleEnv code).isSome then do
      let (init?, _) ← context.run provenance.controlled.env (Registration.action? code)
      if init? != Registration.selected? moduleEnv code then pure none else pure init?
    else pure none
  -- With `linking`, the compiled functions of other modules that `code` calls are linked into
  -- the controlled compilation and into the module's environment (`Decide.linkCallees`); their
  -- declarations are not the module's, so the provenance checks below leave them out.
  -- Search the whole initializer graph up front for an explicitly extended
  -- recording. Keep cut-only and publication attempts at their own bounds.
  let limit := if linking.isSome && limit == Once.maxLinkedDeclarations &&
      certified.largeRecordings.get context.options then 2 * limit else limit
  let linkedEnvs : Environment × Environment × Array Name × Bool ← match linking with
    | none => pure (provenance.controlled.env, moduleEnv, #[], false)
    | some (linkedRef, source, helper?) =>
        -- Retry both environments with exactly the same requested bodies. Linking
        -- unrelated imports makes the kernel recheck a larger translation unit.
        let link : CoreM CertiLean.Tactic.Decide.Links := do
          if exportsOnly then
            return ← CertiLean.Tactic.Decide.linkRecordedSection localExports code
              Once.maxLinkedDeclarations source limit
          if let some helper := helper? then
            match ← CertiLean.Tactic.Decide.linkCallee helper (some source) true with
            | .ok linked => return { linked := #[linked] }
            | .error why => return { unlinked := #[(helper, why)] }
          -- A linked callee outside the initializers of closed terms is a declaration of the
          -- recording, so more links than the largest recording has declarations are of no use.
          if section?.isSome || action?.isSome then
            let root := action?.getD code
            CertiLean.Tactic.Decide.linkRecordedSection (ClosureSection.direct root)
              root Once.maxLinkedDeclarations source limit
          else
            CertiLean.Tactic.Decide.linkRecorded code Once.maxLinkedDeclarations source true limit
        linkedRef.set { kept := limit }
        let (links, controlledEnv) ← context.run provenance.controlled.env link
        let unlinked := links.unlinked
        linkedRef.set { linked := links.linked.map (·.callee), unlinked, kept := limit }
        -- Without a link the recording is the same as before, unless it has to leave the
        -- initializers of closed terms out, or a larger `limit` keeps some that the first one left
        -- out. The second is of use only when the counted route can fill their cells.
        let more : Term.TermElabM Bool := do
          if limit ≤ Once.maxDeclarations then return false
          let .ok recording ← (recordDeclaration code limit).run | return false
          if recording.isCut then
            -- The linker rolled back every initializer helper. Retain the cut
            -- so the larger retry can try the chain before giving up on it.
            linkedRef.modify ({ · with cut := true })
            return false
          if recording.declarationNames.size > Once.maxDeclarations && CountedRoute.fills code recording then
            return true
          if section?.isNone then return false
          -- A stored closure can bring an entire unused body into the
          -- dependency graph. Check the actual section before quoting it.
          let section? := ClosureSection.select? (← getEnv) code recording limit true
          return section?.any (CountedRoute.fills code)
        -- Inspect the unlinked recording only if the linker supplied no
        -- replacement. A monadic bind in the condition would run it every time.
        let useful ← if links.linked.isEmpty && !links.cut then
            if exportsOnly then pure false
            else Prod.fst <$> context.run provenance.controlled.env more
          else pure true
        unless useful do
          unless (← linkedRef.get).cut do linkedRef.set { unlinked }
          let reason := if unlinked.isEmpty then
              s!"{code} calls no function of another module that certify links"
            else s!"certify links no function of another module that {code} calls: \
              {"; ".intercalate (unlinked.toList.map fun (g, why) => s!"{g}: {why}")}"
          return (.rejected { phase := "R (record)", reason }, certifying)
        let (here, moduleEnv) ← context.run moduleEnv link
        unless here.linked.map (·.callee) == links.linked.map (·.callee) && here.cut == links.cut do
          let reason := s!"certify links other functions of other modules for {code} in the \
            module's environment than in its controlled compilation"
          return (.rejected { phase := "R (record)", reason }, certifying)
        linkedRef.modify ({ · with module? := some moduleEnv })
        pure (controlledEnv, moduleEnv, links.linked.foldl (init := #[]) (· ++ ·.declarations),
          links.cut)
  let (controlledEnv, moduleEnv, linkedNames, withoutChains) := linkedEnvs
  let record := match action? with
    | some init => (recordDeclarationWithRoots init [code] limit withoutChains).run
    | none => (recordDeclaration code limit withoutChains).run
  let recording ← match (← context.run controlledEnv record).1 with
    | .ok recording => pure recording
    | .error controlled =>
        match (← context.run moduleEnv record).1 with
        | .error rejection => return (.rejected rejection, certifying)
        | .ok _ =>
            let reason := provenance.controlled.failure code controlled.reason
            return (.rejected { phase := "R (record)", reason }, certifying)
  -- The caller asks for a recording without the initializers of closed terms after one with them.
  if limit == 0 && !recording.isCut then
    return (.rejected { phase := "R (record)", reason := s!"{code} runs no initializer of a closed \
      term, so there is none to leave out" }, certifying)
  let full := recording
  -- With a cut, `countedReads` already bounds members and distinct cells
  -- separately. The discovery bound need not truncate the reader's bodies.
  let bound := if linking.isNone then Once.maxDeclarations
    else if full.isCut then 2 * Once.maxLinkedDeclarations
    else max limit Once.maxLinkedDeclarations
  -- Small local recordings keep the full proof whenever the counted pass
  -- can run. An empty history requests a fresh reader from a saved plan.
  let retry ← match section?, stage with
    | some _, .passes prior _ =>
      let marks ← prior.get
      pure <| marks.isEmpty || marks.any fun mark => mark.1 == .counted && !mark.holds
    | _, _ => pure false
  let projected := match stage with
    | .imports => if caller?.isSome && linking.isNone && action?.isNone then
        ClosureSection.caller? controlledEnv code full bound
      else none
    | _ => none
  let selected := projected.map Prod.fst <|> section?.bind fun _ =>
    if linking.isSome || retry || full.localDeclarations.size > bound then
      ClosureSection.select? controlledEnv code full bound linking.isSome
    else none
  if section?.isSome && (linking.isSome || retry) && selected.isNone then
    return (.rejected { phase := "R (record)", reason := s!"no closure section of {code}" }, certifying)
  if limit > Once.maxLinkedDeclarations && !recording.isCut &&
      recording.declarationNames.size > Once.maxLinkedDeclarations then
    let (.ok cut, _) ← context.run controlledEnv (recordDeclaration code 0 true).run
      | return (.rejected {
          phase := "R (record)", reason := s!"no cut recording for {code}" }, certifying)
    -- Compare the C bodies that the two certificates would actually use.
    -- A closure address has the same prototype in both sections. Its body,
    -- and constants reachable only through that body, do not run here.
    let reader := if selected.isSome then
        (ClosureSection.select? controlledEnv code cut bound true).getD cut
      else cut
    unless cut.isCut && keepsReader code reader (selected.getD full) do
      return (.rejected { phase := "R (record)", reason := s!"the initializer proof for {code} \
        does not fit the reader" }, certifying)
  -- Tell the caller that an omitted chain may still fit a section,
  -- even when the cheap applicability check rejects the cut reader.
  if recording.isCut && limit == Once.maxLinkedDeclarations then
    if let some (link, _) := linking then link.modify ({ · with cut := true })
  unless worthwhile code (selected.getD full) do
    return (.rejected { phase := "R (record)", reason := s!"no route closes the claim of {code} at \
      this recording" }, certifying)
  let context := context.forSize (recordedNodes recording) recording.localDeclarations.size
  if let some (linkedRef, _) := linking then
    linkedRef.modify ({ · with
      limit := context.maxHeartbeats
      declarations := recording.declarationNames.size
      cut := recording.isCut })
  let own := recording.localDeclarations.filter (!linkedNames.contains ·.name)
  if let some reason := provenance.rejection? code own then
    return (.rejected { phase := "R (record)", reason }, certifying)
  if let some reason := moduleDifference? moduleEnv code own then
    return (.rejected { phase := "R (record)", reason }, certifying)
  let some env := certifying | throw <| IO.userError notPreloaded
  -- Keep all provenance checks on the original dependency graph. The section, if used,
  -- is checked against that graph after the recording constant has been evaluated.
  if let (some tried, some _) := (section?, selected) then tried.set true
  let recording := selected.getD full
  -- A failed search on the larger graph says nothing about this section.
  -- Repeat the counted-route test on the bodies we kept. Reject a missing
  -- target before quoting hundreds of declarations for the kernel.
  let (stage, reason?) ← match selected, stage with
    | some _, .passes prior keep => do
      let reason? := TableRoute.untaken? code recording []
      let fresh ← IO.mkRef ((← prior.get).filter (·.1 != .counted))
      Verdict.Last.seeUnless (some fresh) .counted fun _ => reason?
      pure (Verdict.Last.Stage.passes fresh keep, reason?)
    | _, _ => pure (stage, none)
  if let some reason := reason? then
    return (.rejected { phase := "S (selection)", reason }, certifying)
  -- The linked graph can still contain a missing target after opening
  -- the imports. The local graph is a separate attempt with its own imports.
  if let .imports := stage then
    if linking.isSome && action?.isNone then
      if let some reason := TableRoute.missingImport? code recording then
        return (.rejected { phase := "G (checked calls)", reason }, certifying)
  let owner := if action?.isSome then name ++ `certified ++ `registered else name ++ `certified
  let (added, env) ← context.run env (addRecorded recording (owner ++ `record)).run
  let (recordName, evaluated) ← match added with
    | .ok added => pure added
    | .error rejection => return (.rejected rejection, some env)
  let (recordCost, _) ← context.run env (StepCost.since start "record" [recordName])
  let start ← Mark.now
  let bridge := match selected with
    | some _ => ClosureSection.check recordName code full evaluated bound linking.isSome projected.isSome
    | none => bridgeRecorded recordName evaluated
  if let .error rejection := (← context.run moduleEnv bridge.run).1 then
    return (.rejected rejection, some env)
  let (bridgeCost, _) ← context.run env (StepCost.since start "bridge" [])
  if evaluated.isCut || selected.isSome then adapted.modify (·.insert name)
  if let (some (_, names), some report) := (projected, caller?) then
    report.modify ({ · with localCalls := names, cut := full.isCut })
  if let (some part, some (report, _)) := (selected, linking) then
    report.modify (·.inSection part)
  let (counts, _) ← context.run moduleEnv (constructorCounts code)
  let (option, _) ← context.run moduleEnv (optionParameter code)
  let (noTotal?, _) ← context.run moduleEnv (noTotalReason? name)
  -- The statement of `name.certified.total` names `name`: its definition and the constants it
  -- uses that the certifying environment lacks are added, each checked by the kernel.
  let beforeCopy := env
  let (env, copyFailure?, recordOnly) ← match missingDependencies moduleEnv env [name] (blocks := true) with
    | .ok infos =>
      if let some info := infos.find? fun info =>
          info.name != name && (certificateOwner? info.name).isSome then
        return (.rejected {
          phase := "V (validation)"
          reason := s!"{name} depends on {info.name}, a constant of the module named like a \
            certificate of {(certificateOwner? info.name).getD .anonymous}, which certify does \
            not copy into the environment where it proves the certificates"
          costs := #[recordCost, bridgeCost] }, some env)
      if let some (info, other) := infos.findSome? fun info =>
          (privateHomonym? env info.name).map (info, ·) then
        let copy := if info.name == name then s!"{name}"
          else s!"{info.name}, a constant of the module that {name} uses,"
        return (.rejected {
          phase := "V (validation)"
          reason := s!"certify cannot copy {copy} into the environment where it proves the \
            certificates, which has {other}, of the same name without a private prefix"
          costs := #[recordCost, bridgeCost] }, some env)
      if infos.isEmpty then pure (env, none, false) else
      try
        let env := (← context.run env (addDependencies moduleEnv controlledEnv infos)).2
        copied.modify fun names => infos.foldl (fun names info => names.insert info.name) names
        pure (env, none, false)
      catch error =>
        if code != name && (runtimeException? error).isSome then throw error
        let collision ← if code == name then pure false else
          byteIndexCopyCollision moduleEnv controlledEnv env name.getPrefix infos context.options error
        pure (env, some s!"the kernel does not accept the copy of {name}, and of the \
          constants of the module it uses that the environment where certify proves the \
          certificates lacks, into that environment: {error}", collision)
    | .error (.disagreement homonym why) =>
      let some copy := if code == name && homonym == name then
          scopedCopy? moduleEnv controlledEnv env name else none
        | return (.rejected {
            phase := "R (record)"
            reason := s!"{name} depends on {homonym}, a constant of the module that is not the \
              constant {homonym} of the environment where certify proves the certificates ({why})"
            costs := #[recordCost, bridgeCost] }, some env)
      pure (env, some s!"the same private helper occurs as {copy} in the imported module. \
        Only the recorded body is certified.", true)
    | .error uncopied =>
      let recordOnly := match uncopied with
        | .mutual domain => mutualByteIndexRecording moduleEnv controlledEnv env name code domain
        | _ => false
      pure (env, some s!"certify does not copy {name}, which the statement of \
        {name ++ `certified ++ `total} names, into the environment where it proves the \
        certificates: {uncopied.text s!"{name}" (some name)}", recordOnly)
  let env ← if code == name then pure env else do
    if let some reason := copyFailure? then
      if recordOnly then
        let (result, generated) ← context.run env (byteIndexRecordRoute name code).run
        match result with
        | .ok certified => return (.certified { certified with
            totalReason? := some reason
            costs := #[recordCost, bridgeCost] ++ certified.costs }, some generated)
        | .error rejection => return (.rejected { rejection with
            reason := s!"{rejection.reason}; {reason}"
            costs := #[recordCost, bridgeCost] ++ rejection.costs }, some env)
      return (.rejected { phase := "V (validation)", reason, costs := #[recordCost, bridgeCost] }, some env)
    try
      let (added, env) ← context.run env (attachCtorIdx moduleEnv name code)
      if added then copied.modify (·.insert code)
      pure env
    catch error =>
      return (.rejected { phase := "V (validation)", reason := s!"{error}", costs := #[recordCost, bridgeCost] }, some env)
  -- Recover the compiler's closed values from the controlled compilation only.
  -- These guide term reconstruction. The kernel still checks the initializer
  -- and the equation relating the reconstructed term to the source function.
  let env ← own.foldlM (init := env) fun target d => do
    unless isClosedTermName controlledEnv d.name do return target
    if (← context.run target (Compiler.LCNF.getMonoDecl? d.name)).1.isSome then return target
    let some mono := (← context.run controlledEnv (Compiler.LCNF.getMonoDecl? d.name)).1
      | return target
    return Compiler.LCNF.saveMonoDeclCore target mono
  let scopedOnly := recordOnly && code == name
  let close? := if scopedOnly then none else (moduleResidualProof? moduleEnv name).map fun proof =>
    closeWithModuleProof (name ++ `certified ++ `residual) proof
      (copyProofDependencies moduleEnv controlledEnv copied name proof)
  -- At the automatic ceiling, kernel evaluation and the proof of the
  -- imported calls can each fit while the two together time out. Check
  -- the shared equation once as an action of its own. The ordinary
  -- decision still needs exactly this recording and its dependencies
  -- to reuse the check. Explicit and shared limits stay as given.
  let mut pipeline? : Option StepCost := none
  if let .imports := stage then
    if linking.isSome && action?.isNone && context.start.isNone &&
        context.most?.isSome && context.maxHeartbeats == maxAllowance then
      let mark ← Mark.now
      let check := checkPipeline owner (evaluate Config.lp64InlineClosure evaluated)
      let (result, _) ← context.run env (inPhase "K (kernel evaluation)"
        (withOptions (maxRecDepth.set · recordingRecDepth) check)).run
      match result with
      | .error why =>
        let why ← context.explain why
        return (.rejected { why with costs := #[recordCost, bridgeCost] ++ why.costs }, some env)
      | .ok kernel =>
        -- The later step counts the declarations in the final environment.
        pipeline? := some (← context.run env (StepCost.since mark "evaluation_eq" [] kernel)).1
  let run (close? : Option (MVarId → Term.TermElabM Bool)) :=
    context.run env <| Assumed.withPrefix (name ++ `certified)
      (if action?.isSome then Registration.certify name evaluated
       else certifyRecorded code evaluated counts option close? noTotal? stage
         (retryConditional name) >>= Imported.withStderr).run fun base result => do
      let .ok checked := result | return result
      return .ok (← generalizeClaims base (name ++ `certified) checked)
  let (certified, env) ← match stage, close? with
    | .passes .., _ => run close?
    | .imports, _ => run none
    | _, none => run none
    | _, some close => do
      -- A residual left open, which the module closes: again, with the module's proof.
      let first ← run none
      let .error why@{ phase := "G (residual)", residual? := some _, .. } := first.1 | pure first
      noteDropped (.mkSimple "decision without the module's proof of the residual") why.summary
      run (some close)
  -- Charge the first check once, even when the caller proof failed.
  let certified := match pipeline? with
    | none => certified
    | some cost =>
      let charge (costs : Array StepCost) :=
        match costs.findIdx? (fun (x : StepCost) => x.step == cost.step) with
        | some i => costs.modify i fun step => { StepCost.total #[cost, step] with step := cost.step }
        | none => #[cost] ++ costs
      match certified with
      | .ok proof => .ok { proof with
          costs := charge proof.costs
          kernelHeartbeats := proof.kernelHeartbeats.map fun (key, value) =>
            (key, if key == cost.step then value + cost.kernel.heartbeats else value) }
      | .error why => .error { why with costs := charge why.costs }
  -- Why certify did not copy `name` (the kernel's error or `Uncopied.text`), which leaves the
  -- certifying environment without `name`.
  let copyReason? := copyFailure?
  match certified with
    | .ok certified =>
        if scopedOnly && (certified.total?.isSome || mentions beforeCopy env name) then
          return (.rejected {
            phase := "V (validation)"
            reason := s!"the proof of the recorded body of {name} depends on its homonym"
            costs := #[recordCost, bridgeCost] }, some beforeCopy)
        let certified := match copyReason?, certified.total?, noTotal? with
          | some reason, none, none => { certified with totalReason? := some reason }
          | _, _, _ => certified
        let costs := #[recordCost, bridgeCost] ++ (← context.explainCosts certified.costs)
        return (.certified { certified with costs }, some env)
    | .error rejection => do
        let rejection ← context.explain rejection
        let reason := match copyReason? with
          | some copy => s!"{rejection.reason}; {copy}"
          | none => rejection.reason
        return (.rejected { rejection with
            reason := reason, costs := #[recordCost, bridgeCost] ++ rejection.costs }, some env)

/--
The verdict for the function `name` of the module: `generateVerdict`, not certified when it proves
`name.certified.total` and the `name` of the certifying environment, which that theorem names, or
a constant it uses, is not the constant of the module (`constantDisagreement`), and, when
the module has the constants `existing` named like constants the certification of `name`
adds (`certificatesOf`), `checkCertificate` on them against the generated
certificate, after checking that each constant it compares them with is one that certify added
to the certifying environment, neither imported nor a constant of the module that it copied
(`copied`). A constant of the module is never accepted by its name alone.

A constant of `existing` that certify copied, as a function decided before `name`, rejects
`name` before `generateVerdict`: the certificates of `name` would be added beside a constant of
the same name up to a private prefix, which Lean does not do (`privateHomonym?`). Every constant
certify copies named like a certificate is such a function (`generateVerdict` copies no other), so
after `generateVerdict` a constant of `existing` can only be compared with an imported one, and
only when the import closure of `Tactic.Certify.Certify` has a constant named like a certificate
that the module does not import (Lean rejects a private declaration whose name is that of a public
constant the module imports or declares); that closure has none today.
-/
def decideFunction (context : Context) (moduleEnv : Environment) (provenance : Provenance)
    (certifying : Option Environment) (copied : IO.Ref NameSet) (adapted : IO.Ref NameSet)
    (existing : Array Name) (name : Name)
    (linking : Option (IO.Ref LinkReport × Environment × Option Name) := none)
    (stage : Verdict.Last.Stage) (limit : Nat := Once.maxDeclarations)
    (worthwhile : Name → Recording → Bool := fun _ _ => true)
    (section? : Option (IO.Ref Bool) := none) (exportsOnly := false)
    (caller? : Option (IO.Ref LinkReport) := none) :
    IO (Verdict × Option Environment) := do
  let copiedNames ← copied.get
  if let some certificate := existing.find? copiedNames.contains then
    return (.rejected {
      phase := "V (validation)"
      reason := s!"{privateToUserName certificate} is named like a certificate of {name}, and \
        certify has copied it, a function of the module, into the environment where it proves \
        the certificates" }, certifying)
  let (verdict, env?) ← generateVerdict context moduleEnv provenance certifying copied adapted
    name linking stage limit worthwhile section? exportsOnly caller?
  let verdict ← match verdict, env? with
    | .certified certified, some generated =>
        if certified.total?.isNone then pure verdict else
        match (← context.run moduleEnv
            (constantDisagreement generated (name ++ `certified) [name] {})).1 with
        | some reason => pure (.rejected {
            phase := "V (validation)"
            reason := s!"{name}.certified.total is about the {name} of the environment where \
              certify proves the certificates, which is not the {name} of the module: {reason}"
            costs := certified.costs })
        | none => pure verdict
    | _, _ => pure verdict
  if existing.isEmpty then return (verdict, env?)
  let ns := name ++ `certified
  if let (.certified certified, some generated) := (verdict, env?) then
    let imported? := existing.find? fun certificate =>
      let suffix := certificateSuffix ns certificate
      let target := if suffix == `sections || suffix == `sections_eq ||
          suffix == `sections_render then ns ++ `sections_eq
        else privateToUserName certificate
      generated.contains target && (generated.constants.map₂.find? target).isNone
    if let some certificate := imported? then
      return (.rejected {
        phase := "V (validation)"
        reason := s!"{privateToUserName certificate} is named like a certificate of {name}, and \
          the constant it is compared with in the environment where certify proves the \
          certificates is imported"
        costs := certified.costs }, env?)
  let (checked, _) ← context.run moduleEnv
    (checkCertificate name existing (env?.getD moduleEnv) verdict).run
  return (match checked with
    | .ok certified => .certified certified
    | .error rejection => .rejected rejection, env?)

end CertiLeanCertify
