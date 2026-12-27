/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Declaration
import CertiLean.Tactic.Decide.Link
import CertiLeanTest.Decide.LinkedCallees

/-!
# The recording follows the linker's decision to leave initializers out

`both` and `closedOnly` read a closed term whose initializer calls functions of another module.
Linking these adds declarations, so a recording that has room for the initializers without them may
have none with them. The linker then undoes the links and says that the recording has to leave the
initializers out (`Decide.Links.cut`). The size of the recording alone would keep them, now with
calls of functions that no body defines.

* For every limit from below the first of these sizes to above the last: the recording leaves the
  initializers out exactly when the linker has not linked all their calls. It then defines every
  linked function, and no declaration of it calls a function of another module that is not linked.
* Both recordings pass the bridge and get a certificate, also when nothing is linked at all.
* The routes take the once reads of a body in every recording of at most
  `Once.maxLinkedDeclarations` declarations, also when it keeps the initializers.
* A larger counted reader may keep its initializer when its C functions fit the linked
  limit and its declarations fit twice that limit. Crossing either bound rejects the table.
-/

namespace CertiLean.Tactic.LinkedCutTests

open Lean Lean.Compiler.LCNF CertiLean.Tactic.Decide CertiLean.Tactic.Certify

/-- Reads a closed term whose initializer calls `isEven` and `flipFlip`, and calls `flip`. -/
@[noinline] def both (b : Bool) : Bool × Bool :=
  (DecideTests.Linked.flipFlip (DecideTests.Linked.isEven 5), DecideTests.Linked.flip b)

/-- Reads the same closed term and calls no function of another module itself. -/
@[noinline] def closedOnly (n : Nat) : Bool × Nat :=
  (DecideTests.Linked.flipFlip (DecideTests.Linked.isEven 5), n)

/-- Links the callees of `root` and records it, as `certify` does for a rejected function, with room
for `limit` declarations. -/
def linkAndRecord (root : Name) (limit : Nat) :
    Elab.Term.TermElabM (Links × EndToEnd.Recording) := do
  let links ← linkRecorded root Once.maxLinkedDeclarations (← getEnv) true limit
  match ← (recordDeclaration root limit links.cut).run with
  | .ok recording => return (links, recording)
  | .error rejection => throwError "{rejection.phase}: {rejection.reason}"

/-- The functions that the recorded bodies of `recording` call. -/
def called (recording : EndToEnd.Recording) : CoreM (Array Name) :=
  recording.localDeclarations.foldlM (init := #[]) fun names declaration =>
    return names ++ (← calledNames declaration)

/-- The rule of the module comment for `root` at every limit around the boundaries. -/
def follows (root : Name) : Elab.Term.TermElabM Bool := do
  let sizeAt (limit : Nat) : CoreM Nat := withoutModifyingEnv do
    discard <| linkRecorded root Once.maxLinkedDeclarations (← getEnv) true limit
    return (← calledElsewhere #[root]).declarations
  let (small, large) := (← sizeAt 0, ← sizeAt 96)
  unless small < large do return false
  for limit in [small - 1 : large + 2] do
    let fine ← withoutModifyingEnv do
      let (links, recording) ← linkAndRecord root limit
      let names := recording.declarationNames
      let calls ← called recording
      return recording.isCut == decide (limit < large) && names.size ≤ max limit small &&
        links.linked.all (names.contains ·.callee) &&
        links.unlinked.all fun (g, _) => !calls.contains g
    unless fine do return false
  return true

/-- info: true -/
#guard_msgs in
#eval follows ``both

/-- info: true -/
#guard_msgs in
#eval follows ``closedOnly

/-- What `certify` decides for `root` with room for `limit` declarations: the number of linked
functions, whether the recording leaves the initializers out, and the certificate, or the reason why
there is none. -/
def decision (root : Name) (limit : Nat) : Elab.Term.TermElabM (Nat × Bool × String) :=
    withoutModifyingEnv do
  let (links, recording) ← linkAndRecord root limit
  let result ← (show DecisionM Certified from do
    let (name, recording) ← addRecorded recording (root ++ `certified ++ `record)
    bridgeRecorded name recording
    certifyRecordedWithMembers root recording (← constructorCounts root) (← optionParameter root)).run
  return (links.linked.size, recording.isCut, match result with
    | .ok certified => certified.refines.replacePrefix root .anonymous |>.toString
    | .error rejection => s!"{rejection.phase}: {rejection.reason}")

-- With room for everything, and with room for the initializers but not for what they call.
/-- info: ((4, false, "certified.refines"), 0, true, "certified.refines") -/
#guard_msgs in
#eval show Elab.Term.TermElabM _ from do
  let small ← withoutModifyingEnv do
    discard <| linkRecorded ``closedOnly Once.maxLinkedDeclarations (← getEnv) true 0
    return (← calledElsewhere #[``closedOnly]).declarations
  return (← decision ``closedOnly 96, ← decision ``closedOnly small)

/-- The number of once reads that the routes take in the body of `closedOnly`, in its recording with
or without the initializers and with names added that nothing uses, up to `size` declarations. -/
def readsAt (size : Nat) (cut : Bool) : Elab.Term.TermElabM Nat := do
  let .ok recording ← (recordDeclaration ``closedOnly 96 cut).run | throwError "no recording"
  let .ok evaluation := EndToEnd.evaluate EndToEnd.Config.lp64InlineClosure recording
    | throwError "no evaluation"
  let some declaration := recording.localDeclarations.find? (·.name == ``closedOnly)
    | throwError "no declaration"
  let .code code := declaration.value | throwError "no body"
  let names := recording.declarationNames
  let recording := { recording with
    declarationNames := names ++ Array.replicate (size - names.size) `unused }
  return (Once.onceReadsWithin recording evaluation.functions code).length

-- One read in the largest recording with and without the initializers, and none beyond.
/-- info: [1, 1, 0, 0] -/
#guard_msgs in
#eval show Elab.Term.TermElabM _ from do
  let most := Once.maxLinkedDeclarations
  return [← readsAt most false, ← readsAt most true, ← readsAt (most + 1) false,
    ← readsAt (most + 1) true]

-- The extra names do not have local declarations. Only the cut recording can use
-- just the readers. Repeated members have one cell. At the limit no cell fits.
/-- info: [[0, 0, 0], [1, 1, 0]] -/
#guard_msgs in
#eval show Elab.Term.TermElabM _ from do
  let most := Once.maxLinkedDeclarations
  [false, true].mapM fun cut => do
    let .ok recording ← (recordDeclaration ``closedOnly 96 cut).run | throwError "no recording"
    let .ok evaluation := EndToEnd.evaluate EndToEnd.Config.lp64InlineClosure recording
      | throwError "no evaluation"
    let some index := evaluation.definitions.findIdx? (·.declaration.name == ``closedOnly)
      | throwError "no definition"
    let large := { recording with declarationNames :=
      recording.declarationNames ++ Array.replicate (most + 1) `unused }
    return [1, most - 1, most].map fun count =>
      (ContractModule.countedReads large evaluation (List.replicate count index)).length

-- The body limit applies independently, even when the other declarations would fit.
/-- info: true -/
#guard_msgs in
#eval show Elab.Term.TermElabM Bool from withoutModifyingEnv do
  let (_, recording) ← linkAndRecord ``closedOnly 96
  let .ok evaluation := EndToEnd.evaluate EndToEnd.Config.lp64InlineClosure recording
    | throwError "no evaluation"
  let bodies := evaluation.definitions.length
  return recording.declarationNames.size - bodies < bodies &&
    ContractModule.initializerTablesFit recording evaluation bodies &&
    !ContractModule.initializerTablesFit recording evaluation (bodies - 1)

/-- Distinct literals to populate the static table without extra function bodies. -/
local macro "wideStrings" a:num n:num : term => do
  let names := (Array.range n.getNat).map fun i => Syntax.mkStrLit s!"literal{a.getNat + i}"
  `(#[$[$names],*])

/-- A reader with 512 static objects with a closed term whose initializer must be linked. -/
@[noinline] def wide (n : Nat) : Array String × Array String × Bool × Nat :=
  (wideStrings 0 255, wideStrings 255 255,
    DecideTests.Linked.flipFlip (DecideTests.Linked.isEven 5), n)

/-- Same reader with one more static value. -/
@[noinline] def wider (n : Nat) : Array String × Array String × Bool × Nat :=
  (wideStrings 0 255, wideStrings 255 256,
    DecideTests.Linked.flipFlip (DecideTests.Linked.isEven 5), n)

/-- Sizes of both tables and the number of reads from a fully linked recording. -/
def fullReads (root : Name) : Elab.Term.TermElabM (Nat × Nat × Nat) := withoutModifyingEnv do
  let (_, recording) ← linkAndRecord root (2 * Once.maxLinkedDeclarations)
  if recording.isCut then throwError "missing initializer"
  let .ok evaluation := EndToEnd.evaluate EndToEnd.Config.lp64InlineClosure recording
    | throwError "no evaluation"
  let some index := evaluation.definitions.findIdx? (·.declaration.name == root)
    | throwError "no definition"
  let bodies := evaluation.definitions.length
  -- The smallest valid combined budget admits all declarations. A single
  -- step below it must fail even though the function bodies would still fit.
  let half := (recording.declarationNames.size + 1) / 2
  unless bodies < half && ContractModule.initializerTablesFit recording evaluation half &&
      !ContractModule.initializerTablesFit recording evaluation (half - 1) do
    throwError "incorrect declaration limit for the initializer"
  let reads := ContractModule.countedReads recording evaluation [index]
  let full := List.replicate Once.maxLinkedDeclarations index
  unless (ContractModule.countedReads recording evaluation full).isEmpty do
    throwError "the group has no room for its read"
  return (bodies, recording.declarationNames.size - bodies, reads.length)

/-- info: [(7, 512, 1), (7, 513, 1)] -/
#guard_msgs in
#eval [``wide, ``wider].mapM fullReads

end CertiLean.Tactic.LinkedCutTests
