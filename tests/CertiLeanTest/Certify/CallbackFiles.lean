/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Built.CallbackFiles
import CertiLeanTest.Certify.ConditionalWorld
import CertiLeanTest.Certify.EveryWorld

/-!
# Calling across certified files using only the two certificates per entry

The test with `List.findSome?` uses only the generated certificates, without its hand-written
world or any of its proofs about the program. The second test requires an extra function from
another C file. The third uses a function certified inside the same file.
-/

namespace CertiLeanTest.Certify.CallbackFiles

open Lean CertiLean CertiLean.EndToEnd
open ConditionalWorld (headOf)
open ClosureWorld (apply relay)
open EveryWorld (beyond next keep)

/-- Two independent files. The graph may contain closures of either function. -/
noncomputable abbrev search : List CallbackFile :=
  [.of List.findSome?.certified.worlds.input List.findSome?.certified.worlds.certified_in
    List.findSome?.certified.worlds.certifies_built,
   .of headOf.certified.input headOf.certified.certified_in headOf.certified.certifies_built]

/-- The caller condition, heap and C words for `List.findSome?` follow for every graph. -/
theorem search_runs (gives : Source.Model.ForeignAnswers) : CallbackFile.Runs search gives :=
  CallbackFile.runGraphs _ gives (by kernel_rfl)

/-- The entry `beyond` leaves `apply` to another file. -/
noncomputable abbrev first : CallbackFile :=
  .of beyond.certified.input beyond.certified.certified_in beyond.certified.certifies_built

/-- `beyond` by itself is rejected. -/
theorem missing : CallbackFile.check [first] = false := by kernel_rfl

/-- The certificate of `apply` is a member of the module of `relay`. -/
noncomputable abbrev second : CallbackFile :=
  .of relay.certified.input
    relay.certified.callee.CertiLeanTest.Certify.ClosureWorld.apply.certified_in
    (relay.certified.certifies_built.member _ _ _)

/-- Including the other file closes the program and supplies both functions on all graphs. -/
theorem together (gives : Source.Model.ForeignAnswers) :
    CallbackFile.Runs [first, second] gives :=
  CallbackFile.runGraphs _ gives (by kernel_rfl)

/-- `next` builds and certifies `keep`. The caller need not list it as an entry. -/
noncomputable abbrev own : CallbackFile :=
  .of next.certified.input next.certified.certified_in next.certified.certifies_built

/-- The same check covers closures created inside a module. -/
theorem local_callbacks (gives : Source.Model.ForeignAnswers) :
    CallbackFile.Runs [own] gives ∧ ``keep ∈ CallbackFile.names [own] :=
  ⟨CallbackFile.runGraphs _ gives (by kernel_rfl), by decide +kernel⟩

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms search_runs missing together local_callbacks

end CertiLeanTest.Certify.CallbackFiles
