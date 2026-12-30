/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLeanCertify.Generate
public import CertiLeanCertify.Plan
public import CertiLeanCertify.Supplier
public import CertiLeanCertify.Work

/-!
# Last passes and separate certification of callers

By default, try the ordinary decisions and their linked alternatives first. If a
call still has no implementation, check the whole caller and its local
callees under explicit obligations for the imported declarations. This
attempt uses a separate allowance. For a caller with no existing certificate,
a saved plan can try an import proof, a closure section or a reader and its initializer first.
-/

public meta section

open Lean Elab
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

namespace CertiLeanCertify

/-- Recognize limits at the boundary of one decision. Lean's `CoreM.toIO` renders kernel
exceptions as ordinary user errors, without the runtime tag. Match the exact diagnostics from
the running kernel so all other errors (including invalid declarations) still propagate. -/
def decisionLimit? (error : IO.Error) : IO (Option String) := do
  if let some message := runtimeException? error then return some message
  let .userError text := error | return none
  return if (← kernelLimitMessages).contains text then some text else none

/-- Only a failure to find a call target justifies a fresh attempt.
This is a search hint. The proof uses the recorded external declarations,
never a name recovered from the error message. -/
private def missing (rejection : PassRejection) : Bool :=
  !rejection.timedOut && rejection.reason.contains "no call target for"

/-- A rejected dependency audit is final even if a different recording might pass. -/
private def failedAudit (why : Rejection) : Bool :=
  why.phase == "A (audit)" || why.passes.any (·.phase == "A (audit)")

/-- A saved route may avoid an optional search only when the current
proof recovers the named claims and all linked targets in the same C file.
The digest is an additional reason to decline a shortcut. It supplies no
evidence to the kernel. -/
private def RecordingPlan.recovers (plan : RecordingPlan) (context : Context) (name : Name)
    (certifying : Option Environment) (copied : IO.Ref NameSet) (env : Environment)
    (link : LinkReport) (scope : Name := .anonymous) : IO Bool := do
  -- The same theorem name on a smaller C file can leave extra calls
  -- to the caller. Require all previously linked bodies as well.
  let targets := Std.HashSet.ofArray (link.linked.map toString)
  unless plan.linked.all targets.contains do return false
  let some before := certifying | return false
  let names := (addedTheorems before env (← copied.get)).map toString
  unless plan.claims.all names.contains do return false
  -- Prototypes and definitions can have the same name. A changed
  -- recording cancels the hint, even when the callee list agrees.
  if let some digest := plan.digest? then
    let key := name ++ `certified ++ scope ++ `record
    unless env.contains key do return false
    let (recording, _) ← context.run env (evalRecording key)
    return recording.output.toOption.map cDigest == some digest
  return true

/-- A hint and a retry execute exactly the same checks. Roll back the
copied declarations and adaptation flags if the attempt fails. -/
private def tryChoice (context : Context) (moduleEnv : Environment) (provenance : Provenance)
    (certifying : Option Environment) (copied adapted : IO.Ref NameSet) (existing : Array Name)
    (name : Name) (work : Ledger) (link : Option LinkedPass) (choice : RecordingChoice)
    (before : NameSet) (split := false) : IO (Verdict × Option Environment × LinkReport) := do
  let report ← IO.mkRef ({} : LinkReport)
  let withLinks := link.map fun l => (report, l.source, none)
  let limit := if link.isSome then Once.maxLinkedDeclarations else Once.maxDeclarations
  let ctx := (link.map (·.context)).getD context
  let limit := if split && link.isSome && ctx.most?.isSome then limit + limit else limit
  let saved ← copied.get
  let savedAdapted ← adapted.get
  copied.set before
  adapted.set (savedAdapted.erase name)
  let attempt ← try
      let whole := choice == .counted || choice == .linkedCounted
      if choice == .first then
        let seen ← IO.mkRef []
        work.decide "first" <|
          decideFunction ctx moduleEnv provenance certifying copied adapted existing name
            none (.old seen)
      else if whole || choice == .reader || choice == .linkedReader then
        -- A proof about a full table must not be replayed on a smaller
        -- section. The mark chooses just the counted pass. Its validator
        -- still checks every member of the new table before publication.
        let reader ← IO.mkRef []
        let section? ← if whole then do
            Verdict.Last.see (some reader) .counted
            pure none
          else some <$> IO.mkRef false
        work.decide (if link.isSome then "linked last passes" else "last passes") <|
          decideFunction ctx moduleEnv provenance certifying copied adapted existing name
            withLinks (.passes reader) limit (section? := section?)
      else
        work.decide (if choice == .exports then "local exports" else "separate imports") <|
          decideFunction ctx moduleEnv provenance certifying copied adapted existing name
            withLinks .imports limit (exportsOnly := choice == .exports) (caller? := some report)
    catch error =>
      let some reason ← decisionLimit? error | throw error
      pure (.rejected { phase := runtimePhase, reason, timedOut := isTimeout error }, none)
  match attempt with
  | (.certified c, some after) =>
    work.keep
    return (.certified c, some after, ← report.get)
  | (.certified _, none) => throw <| IO.userError "missing caller proof environment"
  | (.rejected why, _) =>
    copied.set saved
    adapted.set savedAdapted
    return (.rejected why, certifying, {})

/-- Retry with the full linked file when the obstruction occurs there.
Before linking other modules, resolve any forward declaration naming an export
of the same file. This avoids checking a translation unit that already defines
a symbol left in the imports. Every attempt checks names, provenance, declared
externs and axioms.
Restore the original report and name sets on rejection. -/
private def checkOpenCalls (context : Context) (moduleEnv : Environment) (provenance : Provenance)
    (certifying : Option Environment) (copied adapted : IO.Ref NameSet) (existing : Array Name)
    (name : Name) (work : Ledger) (linking? : Option LinkedPass)
    (before : NameSet) (why : Rejection) (env : Option Environment) (linked : LinkReport) :
    IO (Verdict × Option Environment × LinkReport) := do
  if failedAudit why || !why.passes.any missing then return (.rejected why, env, linked)
  let mut rejected := why
  let localFirst := !(exportAttr.ext.getState moduleEnv).2.isEmpty
  let choices : List (Option LinkedPass × RecordingChoice) :=
    (if localFirst then linking?.toList.map fun l => (some l, .exports) else []) ++
    linking?.toList.map (fun l => (some l, .linked)) ++ [(none, .direct)]
  for (link, choice) in choices do
    unless choice == .exports || why.passes.any (fun p => missing p && p.linked == link.isSome) do
      continue
    let attempt ← tryChoice context moduleEnv provenance certifying copied adapted existing
      name work link choice before
    match attempt.1 with
    | .certified _ => return attempt
    | .rejected err =>
      if failedAudit err then
        return (.rejected err, env, linked)
      rejected := { rejected with passes := rejected.passes.push {
        pass := "imports", phase := err.phase, reason := err.reason, linked := link.isSome,
        timedOut := err.timedOut } }
  return (.rejected rejected, env, linked)

/-- Linking the body of a closure can prove its calls at every nesting depth. Keep
every earlier claim under its own name. Require the extra claim chosen by the report
to assume only the runs of argument closures. -/
private def addLinkedClosures (function : Name) (first second : Certified)
    (before original : Environment) (firstCopies secondCopies : NameSet) :
    Term.TermElabM (Except String Certified) := do
  let env ← getEnv
  let added := addedTheorems before env secondCopies
  let (next, roles) ← listedClaims function second added
  let (old, listed) ← withEnv original <|
    listedClaims function first (addedTheorems before original firstCopies)
  unless first.refines == second.refines && added.contains second.refines &&
      added.contains next.reported && !original.contains next.reported do
    return .error s!"no additional claim beside {first.refines}"
  let lost ← lostClaims function before original listed roles added
  unless lost.isEmpty do return .error s!"missing original claims: {lost}"
  unless next.domains.all old.domains.contains && next.premises? == some #[nestedClosuresPremise] &&
      (initializersRun env next.reported).isEmpty && (claimAssumptions env added.toList).isEmpty do
    return .error s!"the linked claim has another requirement at {next.reported}"
  let some info := env.find? next.reported | return .error s!"missing {next.reported}"
  unless (← closureRuns? info.type).any fun runs => runs.arguments && runs.built? == some #[] do
    return .error s!"unproved calls of built closures at {next.reported}"
  return .ok (← inPlaceOf function first second)

/-- The verdict of `name` with the last passes (`certifyRecordedWithMembers`) after its whole old
verdict: `old seen`, the decision of `name` at `.old seen` with every fallback of the caller after
it (the rerun with the module's proof of the residual in `generateVerdict`, and for a function of
the report the linked retry); only
when that verdict is a rejection and `seen` marks a pass whose test holds, `decideFunction` at
`.passes seen` from `certifying` with the names copied and adapted before `old`, in its own
heartbeats (`Context.run`). When these passes reject `name` too and the linked retry of `old` marked
the pass `counted` or `applied` in its second list, these two alone decide `name` with the functions
of other modules linked (`linking?`: the context, source and publication budget of a linked
retry). When a limit of heartbeats stopped the pass `counted` there, that pass alone decides `name`
again, as `furtherAttempts` says, and each of these attempts keeps its reasons (`tryFurther`). A
local proof that needs warm cells can also improve by linking
the counted pass, subject to the same budget and preservation check as a publication. A local
claim that needs the runs of built closures can gain another claim from both linked passes,
with every earlier claim kept (`addLinkedClosures`). A certificate
of the linked retry of `old` that needs them can improve by the same decision with more
initializers (`improveLinked`), on a budget of its own (`LinkedPass.improvements`), and so can a
local one when the linked decision that should close it left them out. The result is
the first certification, with any such improvement and its linked functions. A failed local counted
pass can also check just the reader before linking, keeping only a full graph proof with at most
the argument closure premise. When no pass succeeds and an import is missing,
try a caller proof over an explicit import table. If that also fails, return the verdict of `old` with
the names `old` copied and adapted and with the reasons of the passes (`Rejection.passes`), of those
with linked functions too (`PassRejection.linked`). So a function that `old` certifies keeps its
verdict. With an explicit search plan and no existing declarations to protect, try the
suggested caller proof first. It must pass the same kernel and axiom checks. A stale
choice falls back to the ordinary search. `timings` reports the passes tried and
`work` records each decision and the fate of its certificate. -/
def decideLast (context : Context) (moduleEnv : Environment) (provenance : Provenance)
    (certifying : Option Environment) (copied adapted : IO.Ref NameSet) (existing : Array Name)
    (name : Name) (timings : Bool) (work : Ledger)
    (linking? : Option LinkedPass)
    (old : Verdict.Last.Seen → Verdict.Last.Seen → IO (Verdict × Option Environment × LinkReport))
    (plan? : Option RecordingPlan := none) :
    IO (Verdict × Option Environment × LinkReport) := do
  let copiedBefore ← copied.get
  let linkedSeen ← IO.mkRef []
  let linkedRef ← IO.mkRef ({} : LinkReport)
  -- The old linked attempt already established that this counted pass is
  -- applicable. Only spend its allowance on a reader with unproved
  -- initialization. Its proof runs the chains of the closed terms, so the
  -- recording keeps them up to the limit of a publication, and of a linked one in
  -- a `further` decision. The routes that gave `c` (the `passes` or the old ones)
  -- decide the larger recording. Restore both sets of names whenever the first
  -- proof wins, and say what the other one recorded.
  let closeReader (c : Certified) (original : Environment) (passes linked further : Bool)
      (stored := false) (untried := false) :
      IO (Except Recorded (Certified × Environment)) := do
    let some link := linking? | return .error {}
    let link := if further then { link with publications := link.improvements } else link
    let some before := certifying | return .error {}
    let seen ← linkedSeen.get
    let marks := seen.filter fun mark => mark.1 == .counted && mark.holds
    let warm := needsInitialization original name c.refines
    -- A local application can leave out the body of a closure with imported callees.
    -- Both linked passes must have passed their checks in the earlier decision.
    let built := !warm && passes && !linked && !further && !marks.isEmpty &&
      !original.contains (name ++ `certified.refines_graph) &&
      seen.any (fun mark => mark.1 == .applied && mark.holds) &&
      (original.find? c.refines).any fun info => (leadingBinders info.type).any fun (_, type) =>
        type.isAppOf ``CertiLean.EndToEnd.Closing.BuiltClosuresRun
    -- A callback entry can stop selection on the full file even when its
    -- body is never run by the reader. Recompute selection on the linked
    -- section when the local proof still expects initialized cells.
    let projectReader := passes && warm && !linked && existing.isEmpty &&
      (stored || marks.isEmpty && seen.any (·.1 == .counted))
    if !built && !projectReader && (!warm || marks.isEmpty && (passes || !untried)) then
      return .error {}
    -- The general theorem may require placement at arbitrary memories even when the graph
    -- theorem selected for this function has discharged it. Run the same selection as the
    -- report. A theorem already in the environment cannot suppress an initializer proof.
    let graph := name ++ `certified.refines_graph
    if warm && !before.contains graph && original.contains graph then
      let added := addedTheorems before original (← copied.get)
      if added.contains graph then
        let (claim, _) ← context.run original (reportedClaim name c.refines added)
        if claim.reported == graph && claim.premises? == some #[] &&
            (initializersRun original graph).isEmpty then return .error {}
    let some (size, retry) ← link.retry? context moduleEnv name timings | return .error {}
    let localCopies ← copied.get
    let localAdapted ← adapted.get
    let start ← allHeartbeats
    let stage ← if built then pure (.passes linkedSeen true)
      else if passes then pure (.passes (← IO.mkRef marks)) else .old <$> IO.mkRef []
    let worthwhile := if further || projectReader then CountedRoute.fills else fun _ _ => true
    let attempt (project : Bool) : IO (Option (Certified × Environment)) := do
      let section? ← if project then some <$> IO.mkRef false else pure none
      let limit := if project then 2 * Once.maxLinkedDeclarations
        else if further then Once.maxLinkedDeclarations else publicationDeclarations
      copied.set copiedBefore
      adapted.set (localAdapted.erase name)
      let trial ←
        work.decide (if project then "linked initializer section"
          else if further then "larger linked reader" else "linked reader") <|
          decideFunction retry moduleEnv provenance
            certifying copied adapted existing name (some (linkedRef, link.source, none))
            stage limit worthwhile section?
      if let (.rejected why, _) := trial then
        if failedAudit why then throw <| IO.userError s!"{name}: {why.summary}"
      let (.certified candidate, some next) := trial | return none
      let newCopies ← copied.get
      let comparing := retry.comparing (← linkedRef.get).limit
      let adopt := if built then addLinkedClosures
        else if linked then improveLinked else adoptLinked
      work.enter "comparison"
      match ← comparing.run next (adopt name c candidate before original localCopies newCopies) with
      | (.error why, _) =>
        work.drop why
        if timings then
          IO.eprintln s!"certify: {name} keeps its {if linked then "first linked" else "local"} \
            claim: {why}"
        return none
      | (.ok adopted, next) =>
        copied.set (keptCopies next localCopies newCopies)
        return some (adopted, next)
    let found ← try
      let first ← attempt projectReader
      -- Retry only when the first attempt cut the recording before selecting
      -- a section. Both paths check the retained C items and compare claims.
      if first.isSome || projectReader || !further || !(← linkedRef.get).cut then pure first
      else attempt true
    catch error =>
      let some reason ← decisionLimit? error | throw error
      noteDropped (.mkSimple "certificate of the linked reader") reason
      pure none
    let used := (← allHeartbeats) - start
    link.publications.modify (·.add size used found.isSome)
    if timings then
      let what := if further then "larger linked recording" else "linked counted reader"
      let limit := (retry.comparing (← linkedRef.get).limit).maxHeartbeats
      IO.eprintln s!"certify: {name} {what} spent {used / 1000} of its \
        {limit / 1000} thousand heartbeats, kept {found.isSome}"
    if let some better := found then
      work.keep (beside := keepsLocal better.1)
      return .ok better
    copied.set localCopies
    adapted.set localAdapted
    let last := (← linkedRef.get).toRecorded
    linkedRef.set {}
    return .error last
  if let some plan := plan? then
    let choice := plan.choice
    let paired := choice == .initializedReader
    let localOnly := choice == .first || choice == .direct || choice == .reader || choice == .counted
    if existing.isEmpty && (localOnly || linking?.isSome) then
      let previous ← adapted.get
      let link := if localOnly || paired then none else linking?
      let index := (← work.get).decisions.size
      let attempt ← tryChoice context moduleEnv provenance certifying copied adapted existing
        name work link (if paired then .reader else choice) copiedBefore plan.split
      match attempt with
      | (.certified c, some original, first) =>
        -- A cut recording can check the reader but omit the initialization
        -- claim. Discard that shortcut, including both halves of a planned
        -- pair, before falling through to the ordinary search.
        let scope := if c.fragment == "registeredAction" then `registered else .anonymous
        let recovers := fun env link => plan.recovers context name certifying copied env link scope
        if paired then
          if let .ok (better, next) ← closeReader c original true false false true then
            if ← recovers next (← linkedRef.get) then
              return (.certified better, some next, ← linkedRef.get)
        else if ← recovers original first then
          return attempt
        copied.set copiedBefore
        adapted.set previous
        linkedRef.set {}
        work.modify fun w =>
          { w with decisions := w.decisions.mapIdx fun i d =>
              if i < index then d else { d with kept := false } }
      | (.rejected why, _, _) =>
        if failedAudit why then return attempt
      | (.certified _, none, _) => throw <| IO.userError "missing reader proof environment"
  let seen ← IO.mkRef []
  let (verdict, env, linked) ← old seen linkedSeen
  -- A cut, skipped or interrupted publication can leave no pass marked. The larger recording
  -- must still pass `CountedRoute.fills` before any proof work starts.
  let untried := linked.deferred || (linked.cut && linked.declarations == 0)
  if let (.certified c, some original) := (verdict, env) then
    if linked.deferred || linked.improvable then
      -- A local certificate has the report of a retry that gave none, without its declarations.
      if let .ok (better, next) ← closeReader c original false (linked.declarations != 0) true
          (untried := untried) then
        return (.certified better, some next, ← linkedRef.get)
    else if linked.declarations == 0 && existing.isEmpty &&
        original.contains (name ++ `certified.refines_counted) &&
        !original.contains (name ++ `certified.refines_initial_cells) &&
        needsInitialization original name c.refines then
      -- The full table may include an unlinked helper that is only stored.
      -- Check the smaller file and require the usual correspondence with the
      -- complete recording before comparing the two statements.
      if let .ok (better, next) ← closeReader c original true false true true then
        return (.certified better, some next, ← linkedRef.get)
  let .rejected first := verdict | return (verdict, env, linked)
  linkedSeen.modify (·.filter fun (pass, _) => pass == .counted || pass == .applied)
  let copiedAfter ← copied.get
  let adaptedAfter ← adapted.get
  let mut tried := first.passes
  let attempts := (context, none, Once.maxDeclarations, seen) :: (linking?.map fun link =>
    (link.context, some (linkedRef, link.source, none), Once.maxLinkedDeclarations,
      linkedSeen)).toList
  -- First exhaust the usual proofs, including links to other modules.
  -- A callback body can stop the counted pass even in a small graph.
  -- In that case retry just the reader and record its callback obligations.
  let schedule := attempts.map (false, ·) ++ attempts.map (true, ·)
  for (retry, context, linking, most, seen) in schedule do
    let wide := linking.isSome && (linked.cut || linked.declarations > Once.maxDeclarations)
    if retry && (wide || !existing.isEmpty) then continue
    let marks ← seen.get
    let eligible := ((marks.filter (·.holds)).map (·.1.text)).eraseDups
    let passes := if retry then [] else eligible
    -- A callback-only dependency may have exhausted the linker before
    -- it reached a direct call. In that case the ordinary pass had no
    -- complete graph on which to run its selection test.
    let newSection := (wide || retry) && existing.isEmpty &&
      !eligible.contains Verdict.Last.counted.text && marks.any (·.1 == .counted)
    if retry && !newSection then continue
    if !retry && passes.isEmpty then
      tried := tried ++ (Verdict.Last.untaken marks).map ({ · with linked := linking.isSome })
      unless newSection do continue
    if timings then
      let planned := if newSection then Verdict.Last.counted.text :: passes else passes
      IO.eprintln s!"certify: {name} decided again at the last passes {planned}\
        {if linking.isSome then " with the linked functions of other modules" else ""}"
    -- The local section can succeed after an unsuccessful link. Its report
    -- must describe the selected recording, without the abandoned callee list.
    if linking.isNone then linkedRef.set {}
    let started ← allHeartbeats
    -- The combined limit bounds discovery. Before any proof, `keepsReader` also
    -- checks the body limit. The linker's cap on imported functions stays unchanged.
    let separate := linking.isSome && linked.cut && context.most?.isSome &&
      (newSection || passes.contains Verdict.Last.counted.text)
    let attempt (split : Bool) (section? : Option (IO.Ref Bool) := none)
        (checked : Verdict.Last.Seen := seen) :
        IO (Verdict × Option Environment) := do
      copied.set copiedBefore
      adapted.set (adaptedAfter.erase name)
      try
        work.decide (if linking.isSome then "linked last passes" else "last passes") <|
          decideFunction context moduleEnv provenance certifying copied adapted existing name linking
            (.passes checked) (if split then most + most else most) (section? := section?)
      catch error =>
        let some reason ← decisionLimit? error | throw error
        pure (.rejected { phase := runtimePhase, reason, timedOut := isTimeout error }, none)
    -- Earlier proof routes have rejected the root. When a linked recording
    -- overflowed, a search restricted to direct calls can fit its initializers.
    -- If the smaller attempt fails at any stage, including linking, retry
    -- with the ordinary graph and the original allowance.
    let localSection := linking.isNone && passes == [Verdict.Last.counted.text]
    let trySection := existing.isEmpty && (localSection || separate || newSection ||
      (wide && passes.contains Verdict.Last.counted.text))
    let sectionTried ← IO.mkRef false
    let mut passed ← attempt separate (if trySection then some sectionTried else none)
    if trySection && separate && (passed.1 matches .rejected _) then
      let report ← linkedRef.get
      -- A larger search can find a table that the reader cannot use. Keep
      -- the direct imports but retry with the ordinary initializer budget.
      if report.declarations > most || report.declarations == 0 then
        if let .rejected why := passed.1 then
          noteDropped (.mkSimple "closure section with initializers") why.summary
        if timings then IO.eprintln s!"certify: {name} retrying a section with the ordinary table"
        linkedRef.set {}
        passed ← attempt false (some sectionTried)
    if trySection && (retry || linking.isSome || (← sectionTried.get)) then
      if timings then IO.eprintln s!"certify: {name} tried a closure section"
      if let .rejected why := passed.1 then
        if timings then IO.eprintln s!"certify: {name} closure section: {why.reason}"
        noteDropped (.mkSimple "closure section") why.summary
        linkedRef.set {}
        if passes.isEmpty then
          copied.set copiedAfter
          adapted.set adaptedAfter
          continue
        passed ← attempt separate
    if separate then
      let report ← linkedRef.get
      if report.cut || (0 < report.declarations && report.declarations ≤ most) then
        -- The ordinary attempt has the same recording, including for a later retry.
        linkedRef.modify ({ · with kept := most })
      else
        let filled := name ++ `certified.refines_initial_cells
        -- Keep the portable reader even when evaluating its initializers
        -- also produced a stronger claim specific to 64-bit targets.
        let proved ← match passed.1, certifying, passed.2 with
          | .certified _, some before, some after => do
              if !before.contains filled && after.contains filled &&
                  (initializersRun after filled).isEmpty then pure true
              else
                let target := name ++ `certified.refines_initial_cells_lp64
                if !after.contains target then pure false
                else
                  let reader := name ++ `certified.refines
                  let kept := (claimReport after reader).1.getD #[]
                  pure (targetRun after before target (addedTheorems before after (← copied.get)) kept)
          | _, _, _ => pure false
        unless proved do
          if passed.1 matches .certified _ then
            work.drop "the larger recording did not prove the initializer runs"
          linkedRef.set {}
          passed ← attempt false
    if timings && linking.isSome then
      IO.eprintln s!"certify: {name} spent {((← allHeartbeats) - started) / 1000} thousand \
        heartbeats in these passes, with a limit of {(← linkedRef.get).limit / 1000} for each"
    let mut rejected ← match passed with
      | (.certified c, passedEnv) =>
        work.keep
        if let (none, some original) := (linking, passedEnv) then
          let mut closed ← closeReader c original true false false
          if let .error last := closed then
            if last.improvable then closed ← closeReader c original true false true
          if let .ok (better, next) := closed then
            return (.certified better, some next, ← linkedRef.get)
        return (.certified c, passedEnv, ← linkedRef.get)
      | (.rejected why, _) =>
        -- The passes together, when no pass gave a reason of its own.
        pure <| passReasons (", ".intercalate passes) why
    -- A pass that a limit of heartbeats stopped can certify under a larger one, or on a smaller
    -- recording. These attempts are for the counted pass alone. All steps of one at the same
    -- recording share a limit. Without the initializers each step has the limit, as in the pass
    -- itself when it records the function without them.
    if context.most?.isSome && passes.contains Verdict.Last.counted.text then
      let onlyCounted ← IO.mkRef (marks.filter (·.1 == .counted))
      let recorded := (← linkedRef.get).toRecorded
      let allowance := retryLimit context.maxHeartbeats
      let attempt (kept : Nat) :
          IO (Except Rejection (Certified × Option Environment × LinkReport)) := do
        copied.set copiedBefore
        adapted.set (adaptedAfter.erase name)
        linkedRef.set {}
        let now ← IO.getNumHeartbeats
        let retry := { context with
          maxHeartbeats := allowance
          start := if kept == 0 then none else some now
          most? := if kept == 0 then context.most? else none }
        let (result, next) ← try
            work.decide (attemptText kept) <|
              decideFunction retry moduleEnv provenance certifying copied adapted existing name
                linking (.passes onlyCounted) kept
          catch error =>
            let some reason ← decisionLimit? error | throw error
            pure (.rejected { phase := runtimePhase, reason, timedOut := isTimeout error }, none)
        let report ← linkedRef.get
        -- No limit is set when the function runs no initializer that could be left out.
        if timings && report.limit != 0 then
          IO.eprintln s!"certify: {name} decided again at the linked counted pass alone{
            if kept == 0 then ", without the initializers of closed terms" else ""}, with a limit \
            of {report.limit / 1000} thousand heartbeats"
        return match result with
          | .certified c => .ok (c, next, report)
          | .rejected why => .error why
      match ← tryFurther allowance recorded rejected attempt with
      | .ok (c, next, report) =>
        work.keep
        return (.certified c, next, report)
      | .error reasons => rejected := reasons
    -- A contract can pass the cheap selection and then fail on a dependency
    -- of a callback. Treat the actual rejection just like a failed selection
    -- for a new local section. The section checks its own bodies and the
    -- original C recording, before linking can add unrelated startup duties.
    if !retry && linking.isNone && !trySection && existing.isEmpty &&
        passes.contains Verdict.Last.counted.text then
      if let some why := rejected.find? fun pass =>
          pass.pass == Verdict.Last.counted.text && !pass.timedOut then
        let reader ← IO.mkRef []
        Verdict.Last.seeUnless (some reader) .counted (fun _ => some why.summary)
        let sectionTried ← IO.mkRef false
        if let (.certified candidate, some next) ← attempt false (some sectionTried) reader then
          if let some before := certifying then
            let added := addedTheorems before next (← copied.get)
            let graph := name ++ `certified.refines_graph
            let (claim, _) ← context.run next (reportedClaim name candidate.refines added)
            if (← sectionTried.get) && added.contains graph && claim.reported == graph &&
                claim.domains.isEmpty && (claim.premises? == some #[] ||
                  claim.premises? == some #[nestedClosuresPremise]) &&
                (initializersRun next graph).isEmpty &&
                (claimAssumptions next added.toList).isEmpty then
              work.keep
              return (.certified candidate, some next, {})
          work.drop "the local reader still has obligations beyond argument closures"
    tried := tried ++ rejected.map ({ · with linked := linking.isSome })
    copied.set copiedAfter
    adapted.set adaptedAfter
  checkOpenCalls context moduleEnv provenance certifying copied adapted existing name work
    linking? copiedBefore { first with passes := tried } env linked

end CertiLeanCertify
