/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.Counted.Route
import CertiLean.Tactic.Certify.Publication.IOOutcome
import CertiLean.Tactic.Certify.Publication.IOStarted
import CertiLean.EndToEnd.Closing.Route.IOReplay
import CertiLean.Tactic.Axioms
import CertiLeanCertify.Registration

open Lean Lean.Elab
open CertiLean.Tactic.Certify CertiLean.EndToEnd

namespace CertiLeanTest.Certify.IOPublication

/-- An actual initialization attribute with an object-valued slot. -/
initialize state : IO.Ref (Nat × Nat) ← IO.mkRef (5, 9)

run_cmd Command.liftTermElabM do
  let some fn := getInitFnNameFor? (← getEnv) ``state | throwError "missing initializer"
  let ns := ``state ++ `supplier
  let attempt : DecisionM Certified := do
    let (_, record) ← addRecorded (← recordingFor #[fn, ``state]) (ns ++ `record)
    let .ok e := evaluate CertiLean.EndToEnd.Config.lp64InlineClosure record
      | reject "evaluate" "invalid recorded input"
    let some index := e.definitions.findIdx? (·.declaration.name == fn)
      | reject "evaluate" "missing initializer function"
    let (_, action) ← addRecorded record (``state ++ `certified.registered.record)
    let proof ← CertiLeanCertify.Registration.certify ``state action
    unless proof.refines == ``state ++ `certified.registered.refines do
      reject "registration" "expected a refinement of the supplying action"
    CountedRoute.buildSelected fn ns record e (CountedRoute.membersOf e index)
  if let .error err ← attempt.run then throwError "{err.phase} {err.reason}"

open CertiLean.EndToEnd.IOPublication
open CertiLean.Runtime CertiLean.Source.Model

private noncomputable abbrev file := state.supplier.input
private noncomputable abbrev decl := file.resolved.localDeclarations.toList[2]'(by decide)

/-- The recorded symbol stem includes the package prefix chosen by Lean. -/
private noncomputable abbrev symbol :=
  file.resolved.environment.symbolStem ``state

/-- The actual unit has an early IO error return and the three success statements. -/
private theorem emitted :
    CertiLean.EmitC.InitializationClight.declarationStatements file.resolved.environment decl true =
      .ok (statements symbol file.definition.name) :=
  of_object (fn := file.declaration.name) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The registered declaration and its supplier occur in one file. -/
theorem located :
    Registered state.supplier.input ``state symbol :=
  registered (index := 2) (d := decl) rfl rfl rfl rfl rfl rfl rfl emitted

/-- Selection ties the action's own input to the global and the emitted store. -/
example : Selected state.certified.registered.input ``state symbol :=
  state.certified.registered.assignment

#assert_axioms state.certified.registered.refines state.certified.registered.assignment

/-- The pointer definition has storage in the same file. Its supplier
function is rejected as a slot. -/
theorem storage :
    pointerCheck file symbol = true ∧
      pointerCheck file file.definition.name = false :=
  ⟨rfl, rfl⟩

/-- A distinct same-file function certificate for the slot is impossible. -/
theorem no_entry (candidate : Closing.Input)
    (same : candidate.resolved.context candidate.runtime =
      state.supplier.input.resolved.context state.supplier.input.runtime) :
    candidate.declaration.name ≠ ``state :=
  located.no_input candidate same

/-- A success wrapper, a new two-field record, and a new reference. -/
def returned : State :=
  (((State.empty.allocate (success 2)).1.allocate (record 0 [5, 9])).1.allocate
    (CellKind.ref.object (.heap 1))).1

/-- The post-assignment walk reaches the newly allocated child. -/
theorem shape : Returned returned 0 2 1 0 [5, 9] :=
  ⟨rfl, rfl, rfl, by decide, rfl, rfl⟩

/-- The ordinary worklist starts only after clearing the reference. -/
theorem visits :
    MarkPersistent (.heap 1) (CellPublication.freeze returned 2 .ref (.heap 1))
      (marked returned 2 1 0 [5, 9]) :=
  shape.visit

/-- Dropping the result after the walk keeps the persistent objects. -/
theorem released :
    SynchronousRelease [.heap 0] (marked returned 2 1 0 [5, 9]) []
      ((marked returned 2 1 0 [5, 9]).eraseObject 0) :=
  shape.release

#assert_axioms state.supplier.refines located storage no_entry shape visits released
#assert_axioms StaticPlan.Start.runFramed protect startup Startup.call

end CertiLeanTest.Certify.IOPublication
