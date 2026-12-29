module
import all Init.System.IO
import all Init.System.ST
import all Init.Control.Reader
import all Lake.Build.Fetch
import all Lake.Build.Common
import all Lake.Build.Trace
import all Lake.Build.Job.Monad
import all Lake.Util.Log
import all Lake.Util.EStateT
import all Lake.Build.Context
import all Lake.Util.EquipT
import CertiLean.Tactic.Axioms

/-!
# Lake trace replay

These results concern the actual Lake jobs used by the module builder after reading
a saved trace. They describe every job state, filesystem answer and IO world.
The jobs decide whether to reuse the output. Checking its contents and the
completeness of the input trace requires separate evidence.
-/

namespace CertiLean.Toolchain.Replay
open Lake

variable {ι : Type} [CheckExists ι] [GetMTime ι] (info : ι) (trace : BuildTrace)
    (time : MTime) (fetch : IndexBuildFn RecBuildM) (pkg : Option Package)
    (stack : CallStack BuildKey) (store : BuildStoreRef) (ctx : BuildContext)
    (s : JobState) (w : ST.Internal.Void IO.RealWorld)

/-- Reading old mode supplies the flag from the build configuration without changing the job. -/
private theorem oldModeRun {α : Type} (k : Bool → JobM α) :
    ((getIsOldMode : JobM Bool) >>= k).toFn fetch pkg stack store ctx s w =
      (k ctx.oldMode).toFn fetch pkg stack store ctx s w := by rfl

/-- The second action receives the first action’s result and updated world. -/
private theorem baseBind {α β : Type} (y : BaseIO α) (f : α → BaseIO β) :
    (y >>= f) w = f (y w).val (y w).state := by rfl

variable {fetch pkg stack store ctx s w} in
/-- A successful job passes its result, state and world to its continuation. -/
private theorem bindOk {α β : Type} {x : JobM α} (k : α → JobM β)
    {a : α} {t : JobState} {v : ST.Internal.Void IO.RealWorld}
    (h : x.toFn fetch pkg stack store ctx s w = ⟨.ok a t, v⟩) :
    (x >>= k).toFn fetch pkg stack store ctx s w = (k a).toFn fetch pkg stack store ctx t v := by
  change EStateT.bind (x.run fetch pkg stack store ctx)
    (fun b => (k b).run fetch pkg stack store ctx) s w = _
  unfold EStateT.bind
  change x.run fetch pkg stack store ctx s w = _ at h
  rw [baseBind, h]
  rfl

/-- An empty replay preserves the existing log. -/
private theorem logNil (l : Log) : l ++ (⟨#[]⟩ : Log) = l := by
  cases l
  change Log.mk (_ ++ #[]) = _
  simp

/-- Push one entry now and append the rest in order. -/
private theorem logCons (l : Log) (e : LogEntry) (es : List LogEntry) :
    (l.push e) ++ (⟨es.toArray⟩ : Log) = l ++ (⟨(e::es).toArray⟩ : Log) := by
  change Log.mk (l.entries.push e ++ es.toArray) = Log.mk (l.entries ++ (e :: es).toArray)
  congr 1
  apply Array.toList_inj.mp
  simp

/-- Replaying a log appends all its entries in order and changes no other field or IO state. -/
theorem logRun (log : Log) :
    (log.replay : JobM PUnit).toFn fetch pkg stack store ctx s w =
      ⟨.ok ⟨⟩ {s with log := s.log ++ log}, w⟩ := by
  obtain ⟨⟨es⟩⟩ := log
  unfold Log.replay
  change (forM es.toArray _ : JobM PUnit).toFn _ _ _ _ _ _ _ = _
  rw [List.forM_toArray]
  induction es generalizing s with
  | nil =>
    rw [logNil]
    rfl
  | cons e es ih =>
    have r := ih {s with log := s.log.push e}
    rw [logCons] at r
    exact r

/-- A matching hash requires the output to exist. Only old mode can accept a missing
or different hash by checking the modification time. -/
def decision (saved : Option Hash) (old : Bool) : BaseIO OutputStatus :=
  if some trace.hash = saved then
    OutputStatus.ofHashCheck <$> checkExists info
  else if old then
    OutputStatus.ofMTimeCheck <$> time.checkUpToDate info
  else pure .outOfDate

/-- An accepted trace merges the replay action and appends its saved log. -/
def replayState (data : BuildMetadata) (status : OutputStatus) : JobState :=
  if status.isUpToDate then
    {s with action := s.action.merge .replay, log := s.log ++ data.log}
  else s

/-- The hash check returns the decision and threads the filesystem effects through the job. -/
theorem checkJob (saved : Option Hash) :
    let r := decision info trace time saved ctx.oldMode w
    (checkHashUpToDate' info trace saved time).toFn fetch pkg stack store ctx s w =
      ⟨.ok r.val s, r.state⟩ := by
  simp only [checkHashUpToDate', decision, beq_iff_eq]
  split
  · rfl
  · rw [oldModeRun]
    split <;> rfl

omit [CheckExists ι] in
/-- Old mode requires a strictly newer output. A failed time lookup gives a negative answer. -/
theorem mtimeRun :
    time.checkUpToDate info w =
      match getMTime info w with
      | .ok observed v => ⟨decide (time < observed), v⟩
      | .error _ v => ⟨false, v⟩ := by
  unfold MTime.checkUpToDate
  rw [baseBind]
  unfold EIO.toBaseIO
  cases getMTime info w <;> rfl

/-- For readable metadata, both hash and timestamp successes replay the log.
A rejected output leaves every job field unchanged. -/
theorem valid (data : BuildMetadata) :
    let r := decision info trace time (some data.depHash) ctx.oldMode w
    (SavedTrace.replayIfUpToDate' info trace (.ok data) time).toFn fetch pkg stack store ctx s w =
      ⟨.ok r.val (replayState s data r.val), r.state⟩ := by
  let r := decision info trace time (some data.depHash) ctx.oldMode w
  have check := checkJob info trace time fetch pkg stack store ctx s w (some data.depHash)
  simp only [SavedTrace.replayIfUpToDate']
  rw [bindOk _ check]
  unfold replayState
  split
  · let t := {s with action := s.action.merge .replay}
    have logged := logRun fetch pkg stack store ctx t r.state data.log
    exact bindOk (fun _ => pure r.val) logged
  · rfl

/-- Missing or invalid metadata can still pass the timestamp check in old mode.
There is no saved log to replay, so the job state always stays unchanged. -/
theorem invalid (saved : SavedTrace) (h : ∀ d, saved ≠ .ok d) :
    let r := decision info trace time none ctx.oldMode w
    (SavedTrace.replayIfUpToDate' info trace saved time).toFn fetch pkg stack store ctx s w =
      ⟨.ok r.val s, r.state⟩ := by
  cases saved with
  | ok data => exact (h data rfl).elim
  | missing | invalid =>
    simp only [SavedTrace.replayIfUpToDate', decision, reduceCtorEq, ↓reduceIte]
    rw [oldModeRun]
    split <;> rfl

/-- An old-mode timestamp match never supplies hash evidence. -/
private theorem decisionHash (saved : Option Hash) (old : Bool) :
    (decision info trace time saved old w).val = .hashUpToDate ↔
      some trace.hash = saved ∧ (checkExists info w).val = true := by
  unfold decision
  split
  · rename_i h
    change OutputStatus.ofHashCheck (checkExists info w).val = .hashUpToDate ↔ _
    cases (checkExists info w).val <;> simp [h, OutputStatus.ofHashCheck]
  · rename_i h
    simp only [h, false_and, iff_false]
    split
    · change OutputStatus.ofMTimeCheck (time.checkUpToDate info w).val ≠ .hashUpToDate
      cases (time.checkUpToDate info w).val <;> decide
    · exact OutputStatus.noConfusion

/-- Lake may report a hash hit exactly when readable metadata has the current hash
and the filesystem confirms that the output exists. This holds even in old mode. -/
theorem hashHit (saved : SavedTrace) :
    (∃ t, ((saved.replayIfUpToDate' info trace time).toFn fetch pkg stack store ctx s w).val =
      .ok .hashUpToDate t) ↔
    (∃ data, saved = .ok data ∧ data.depHash = trace.hash ∧ (checkExists info w).val = true) := by
  cases saved with
  | missing | invalid =>
    rw [invalid info trace time fetch pkg stack store ctx s w _ (by simp)]
    simp [decisionHash]
  | ok data =>
    rw [valid]
    simp [decisionHash, eq_comm (a := data.depHash) (b := trace.hash)]

#assert_axioms hashHit valid invalid checkJob logRun mtimeRun
end CertiLean.Toolchain.Replay
