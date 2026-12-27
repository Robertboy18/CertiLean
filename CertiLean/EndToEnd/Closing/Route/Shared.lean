/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.Names

/-!
# One resolver for the local parameters of a recording

The current declaration changes between entries. Its parameter lookup
depends only on the recording's table of local names and types. A shared
reference therefore gives the original decision for every member.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Input

open Lean Lean.Compiler.LCNF CertiLean.EmitC CertiLean.CompCert.V318

/-- The current declaration never changes the resolution of the file. -/
theorem contextAt (input reference : Input)
    (same : input.recording = reference.recording) :
    input.directContext =
      FunctionContext.forDeclaration (reference.resolved.context reference.runtime) input.declaration := by
  have eq : input.resolved = reference.resolved := by
    have first := input.valid.resolved_eq
    have both : input.recording.resolved = .ok reference.resolved := by
      rw [same]
      exact reference.valid.resolved_eq
    exact Except.ok.inj (first.symm.trans both)
  simp only [directContext, eq, runtime, same]

/-- Only the local name and type projections occur in the two parameter
checks, including their uses of the emitter's local expression. -/
private theorem parameters_eq {a b : Direct.Context}
    (names : a.localName = b.localName) (types : a.localType = b.localType) :
    calleeParametersReady a = calleeParametersReady b := by
  have emitted : a.local = b.local := by
    funext x
    simp only [Direct.Context.local, names, types]
  funext locals parameters targets
  induction parameters generalizing targets with
  | nil => cases targets <;> rfl
  | cons p ps ih =>
    cases targets with
    | nil => rfl
    | cons t ts =>
      simp only [calleeParametersReady, parameterReady, objectParameterEntry, emitted, types, ih]

/-- Changing the member used to resolve parameters preserves the entry test
whenever the two inputs come from the same recording. -/
theorem calleeEntryAt_eq (input reference : Input)
    (same : input.recording = reference.recording) :
    input.calleeEntryAt reference = input.calleeEntryCheck := by
  have lookup : calleeParametersReady reference.directContext =
      calleeParametersReady input.directContext := by
    rw [contextAt input reference same]
    exact parameters_eq rfl rfl
  simp only [calleeEntryCheck, calleeEntryAt, lookup]

/-- Sharing the resolver leaves the remainder of the entry test untouched. -/
theorem entryChecksAt_eq (input reference : Input) (same : input.recording = reference.recording)
    (names : Bool) : input.entryChecksAt reference names = input.entryChecksWithNames names := by
  unfold entryChecksWithNames entryChecksAt
  rw [calleeEntryAt_eq input reference same]
  rfl

/-- A successful check with the shared resolver also passes the callee's own
parameter check. This conversion keeps the caller's local-name result separate. -/
theorem of_entryChecksAt (input reference : Input) (same : input.recording = reference.recording)
    {evaluation : Evaluation} (evaluation_eq : input.evaluation = evaluation) {names : Bool}
    (checked : (input.withEvaluation evaluation evaluation_eq).entryChecksAt reference names = true) :
    (input.withEvaluation evaluation evaluation_eq).entryChecksWithNames names = true :=
  (entryChecksAt_eq (input.withEvaluation evaluation evaluation_eq) reference same names).symm.trans checked

/-- The shared entry test proves exactly the indexed callee claim. -/
theorem of_sharedChecks (input reference : Input) (same : input.recording = reference.recording)
    {evaluation : Evaluation} (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).sharedChecks reference = true) :
    input.RouteCalleeReady :=
  of_indexedChecks input reference same evaluation_eq
    (of_entryChecksAt input reference same evaluation_eq checked)

end CertiLean.EndToEnd.Closing.Input
