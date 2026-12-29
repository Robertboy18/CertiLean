module
import all Init.System.IO
import all Init.System.ST
import all Lake.Build.Common
import all Lake.Build.Trace
import CertiLean.Tactic.Axioms

/-!
# Lake build decisions

These lemmas check the installed Lake definitions. Run with
`lake env lean audit/Toolchain.lean`. The filesystem test stays an arbitrary
action, so the proofs do not assume a particular result or a stable filesystem.
-/

namespace CertiLean.Toolchain

open Lake

variable {ι : Type} [CheckExists ι]

/-- A matching dependency hash still requires checking for the output. A mismatch
short-circuits without executing the filesystem action. -/
theorem checkAgainstHash_eq (info : ι) (saved : Hash) (trace : BuildTrace) :
    trace.checkAgainstHash info saved =
      if saved = trace.hash then checkExists info else pure false := by
  by_cases h : saved = trace.hash
  · subst saved
    simp [BuildTrace.checkAgainstHash, andM] <;> rfl
  · have noMatch : (saved == trace.hash) = false := by simp [h]
    simp [BuildTrace.checkAgainstHash, noMatch, h, andM] <;> rfl

/-- The job-level check takes the existence branch whenever the saved dependency
hash matches, for every modification time and even when old mode is enabled. -/
theorem matchingTrace [GetMTime ι] (info : ι) (trace : BuildTrace) (time : MTime) :
    checkHashUpToDate' info trace (some trace.hash) time =
      (OutputStatus.ofHashCheck <$> (liftM (liftM (checkExists info) : FetchM Bool) : JobM Bool)) := by
  simp [checkHashUpToDate'] <;> rfl

/-- Only a successful existence check authorizes reuse on the matching-hash path. -/
theorem reuse_iff (existsOutput : Bool) :
    (OutputStatus.ofHashCheck existsOutput).isUpToDate = true ↔ existsOutput = true := by
  cases existsOutput <;> decide

/-- If the output observed on disk still corresponds to the saved inputs, and
the two input hashes distinguish different inputs, acceptance agrees with a
clean deterministic build. The condition on hashes is local to these two builds. -/
theorem reuse_eq_clean {Input Output : Type} (build : Input → Output)
    (digest : Input → Hash) (saved current : Input) (artifact : Output)
    (info : ι) (trace : BuildTrace) (world : ST.Internal.Void IO.RealWorld)
    (traced : trace.hash = digest current)
    (distinguish : digest saved = digest current → saved = current)
    (intact : (checkExists info world).val = true → artifact = build saved)
    (accepted : (trace.checkAgainstHash info (digest saved) world).val = true) :
    artifact = build current := by
  rw [checkAgainstHash_eq, traced] at accepted
  split at accepted
  · rename_i same
    exact (intact accepted).trans (congrArg build (distinguish same))
  · contradiction

#assert_axioms checkAgainstHash_eq matchingTrace reuse_iff reuse_eq_clean

end CertiLean.Toolchain
