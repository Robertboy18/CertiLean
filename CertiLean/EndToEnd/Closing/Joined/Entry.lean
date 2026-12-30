/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Joined.Calls
public import CertiLean.EndToEnd.Closing.Route.Names

/-!
# Checking entries of a joined module

Every member uses the local C names of the recorded translation unit.
The first entry proves that those names are distinct. Each further entry
still checks its own parameters, lowered function and external name.
-/

public section

namespace CertiLean.EndToEnd.Closing.Input

/-- Distinctness of local C names transfers along equality of recordings. -/
theorem localNamesIndexed_of_entry (input first : Input)
    (same : input.recording = first.recording) (ready : first.CalleeEntryReady) :
    input.localNamesIndexed = true := by
  have locals : input.resolved.internalized.locals = first.resolved.internalized.locals :=
    congrArg (fun r : Recording => r.internalized.locals) same
  rw [localNamesIndexed_eq, NameIndex.localNamesCheck_eq, locals]
  exact decide_eq_true ready.localNamesNodup

/-- Check one entry of a joined module. The first member discharges `locals`
by reduction. The others can use `localNamesIndexed_of_entry`. -/
theorem of_joinedEntryChecks (input : Input) (locals : input.localNamesIndexed = true)
    (checked : (input.isCode && input.functionCheck && input.calleeEntryCheck &&
      input.namesIndexed && input.externNameIndexed) = true) : input.CalleeEntryReady := by
  apply of_joinCallsEntryCheck_of_evaluation_eq (input := input) rfl
  rw [withEvaluation_eq, joinCallsEntryCheck, ← localNamesIndexed_eq, locals, Bool.and_true,
    ← namesIndexed_eq, ← externNameIndexed_eq]
  exact checked

end CertiLean.EndToEnd.Closing.Input
