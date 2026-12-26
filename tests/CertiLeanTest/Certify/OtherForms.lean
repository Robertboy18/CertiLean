/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanCertify.Report

/-!
# A claim of another form is recorded

Many steps of certify build a claim from another one. They recognize the claim that they read, its proof or its runtime
by the form. When a step finds another form, it adds no claim, and it writes an entry in the list `dropped` of the
report (`noteOtherForm`). Without the entry, a change of a statement would take the claims of later steps away without a
word.

Each test here states a claim of a certificate again under a definition (`restate`): the same claim in another form. The
step then has to give one entry, with the name of the claim that it doesn't add and with the claim that it read
(`expect`). The certificates themselves give no such entry (`certify_ordinary`).

`voidParameterCheck` has no entry. It rejects a claim whose head it doesn't know (`Heap.CoveredReadVoid`).
-/

namespace CertiLeanTest.Certify.OtherForms

open Lean Meta Elab
open CertiLean CertiLean.EmitC CertiLean.EndToEnd CertiLean.Tactic.Certify CertiLeanCertify

/-! ## The certificates -/

/-- Certify `id`, a declaration of this module or of an imported one, as `lake exe certify` does, with the claim that
the report chooses. No step finds a claim of another form. -/
elab "certify_ordinary " id:ident : command => Command.liftTermElabM do
  let f ← realizeGlobalConstNoOverload id
  let before ← getEnv
  let action : DecisionM Certified := do
    let recording ← if (before.getModuleIdxFor? f).isSome then
        pure (← addRecorded (← Imported.recordImported #[f]) (f ++ `certified.record)).2
      else pure (← prepareDeclaration f).2.1
    certifyRecorded f recording (← constructorCounts f) (← optionParameter f) (retry := retryConditional f)
  collectDropped
  let .ok verdict ← action.run | throwError "rejected {f}"
  let added := addedTheorems before (← getEnv)
  discard <| reportedClaim f verdict.refines added
  discard <| closureRunRows (added.toList.map ("claim", ·)) none
  for (step, reason) in ← takeDropped do
    if (reason.splitOn "has another form").length > 1 then throwError "{step}: {reason}"

/-- The first entry of a list. -/
def first? : List α → Option α
  | [] => none
  | x :: _ => some x

/-- The value of a result. -/
def result : Except ε α → Option α
  | .ok a => some a
  | .error _ => none

/-- The numbers below `n`. -/
def below (n : Nat) : List Nat := loop n []
where
  loop : Nat → List Nat → List Nat
  | 0, found => found
  | n + 1, found => loop n (n :: found)

/-- Whether a number is at most an optional bound, or both are missing. -/
def bounded (bound : Option Nat) (n : Nat) : Bool :=
  match bound with
  | some bound => n ≤ bound
  | none => true

/-- Applies a function two times. -/
def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)

certify_ordinary first?
certify_ordinary result
certify_ordinary below
certify_ordinary bounded
certify_ordinary twice
certify_ordinary Std.Time.Month.instOfNatOrdinal._aux_1

/-! ## Claims of another form -/

/-- The name `name` under `CertiLeanTest.Certify.OtherForms.other`, for the claims of a test. -/
def other (name : Name) : Name := `CertiLeanTest.Certify.OtherForms.other ++ name

/-- Adds the theorem `name : type := value`. -/
def state (name : Name) (type value : Expr) : MetaM Unit :=
  addDecl <| .thmDecl { name, levelParams := [], type, value }

/-- Adds the definition `name := value` and gives the constant. -/
def define (name : Name) (value : Expr) : MetaM Expr := do
  addDecl <| .defnDecl (← mkDefinitionValInferringUnsafe name [] (← inferType value) value .abbrev)
  return mkConst name

/-- States the theorem `claim` again as `name`, under a definition: the same claim in another form. -/
def restate (claim name : Name) : MetaM Unit := do
  state name (← define (name.appendAfter "_form") (← getConstInfo claim).type) (mkConst claim)

/-- Keep the two cell binders visible to the readers of once claims. Wrapping the entire
statement lets their telescope unfold the definition before they inspect the conclusion. -/
def restateCells (claim name : Name) : MetaM Unit := do
  let type ← forallBoundedTelescope (← getConstInfo claim).type (some 2) fun binders body => do
    let form ← define (name.appendAfter "_form") (← mkLambdaFVars binders body)
    mkForallFVars binders (mkAppN form binders)
  state name type (mkConst claim)

/-- States the theorem `claim` again as `name` in the same form, with the same proof. -/
def copy (claim name : Name) : MetaM Unit := do
  let info ← getConstInfo claim
  let some proof := info.value? true | throwError "no proof of {claim}"
  state name info.type proof

/-- The claim `claim` with a definition of its own in the place of the argument `index` of its conclusion. -/
def restatePart (claim name : Name) (index : Nat) : MetaM Unit := do
  let type ← forallTelescope (← getConstInfo claim).type fun binders conclusion => do
    let part ← define (name.appendAfter "_part") conclusion.getAppArgs[index]!
    mkForallFVars binders (mkAppN conclusion.getAppFn (conclusion.getAppArgs.set! index part))
  state name type (mkConst claim)

/-- The entries in the list `dropped` that `action` gives. The environment is afterwards as before. -/
def entriesOf {α : Type} (action : TermElabM α) : TermElabM (List (Name × String)) :=
  withoutModifyingEnv do
    collectDropped
    discard action
    return (← takeDropped).toList

/-- Check that `action` gives one entry, for the claim `step`: `what` has another form. -/
def expect {α : Type} (step : Name) (what : String) (action : TermElabM α) : TermElabM Unit := do
  let found ← entriesOf action
  let [(name, reason)] := found | throwError "{step}: {found}"
  unless name == step && reason.startsWith s!"{what} has another form: " do throwError "{name}: {reason}"

/-- A step of a test may add nothing. -/
def noHooks : Module.Hooks where
  addDefinition name _ _ _ := throwError "{name} is added"
  addTheorem name _ _ _ := throwError "{name} is added"

/-- Check that `action` gives no entry. -/
def expectNone {α : Type} (action : TermElabM α) : TermElabM Unit := do
  let found ← entriesOf action
  unless found.isEmpty do throwError "{found}"

-- The claims from the counted retry: at the original runtime, on images and at the original source model.
run_elab do
  let ns := other `retry
  let typed := ns ++ `typed_reached_assumed
  let counted := ns ++ `refines_counted
  let header := ns ++ `refines_header
  expect header s!"{typed}" do
    restate ``first?.certified.typed_reached_assumed typed
    headerReplay? ns
  expect header s!"the runtime of {typed}" do
    restatePart ``first?.certified.typed_reached_assumed typed 1
    copy ``first?.certified.refines_counted counted
    headerReplay? ns
  expect header s!"{counted}" do
    copy ``first?.certified.typed_reached_assumed typed
    restate ``first?.certified.refines_counted counted
    headerReplay? ns
  expect header s!"the proof of {counted}" do
    copy ``first?.certified.typed_reached_assumed typed
    state counted (← getConstInfo ``first?.certified.refines_counted).type (mkConst ``first?.certified.refines_counted)
    headerReplay? ns
  expectNone do
    copy ``first?.certified.typed_reached_assumed typed
    copy ``first?.certified.refines_counted counted
    headerReplay? ns
  let images := ns ++ `refines_counted_images
  expect images s!"{counted}" do
    restate ``result.certified.refines_counted counted
    countedImages? ``result.certified.refines counted images
  expectNone (countedImages? ``result.certified.refines ``result.certified.refines_counted images)
  let source := ns ++ `refines_counted_source
  let reached := ns ++ `refines_counted_reached
  expect source s!"{reached}" do
    restate ``first?.certified.refines_counted_reached reached
    countedSource? ``first?.certified.typed_reached_assumed reached source
  expect source s!"the source program of {reached}" do
    restatePart ``first?.certified.refines_counted_reached reached 3
    countedSource? ``first?.certified.typed_reached_assumed reached source
  expectNone (countedSource? ``first?.certified.typed_reached_assumed ``first?.certified.refines_counted_reached source)

-- The claims from the first certificate at the reached memories.
run_elab do
  let ns := other `first
  let assumed := ns ++ `refines_reached_assumed
  expect (ns ++ `refines_numbers) s!"{assumed}" do
    restate ``below.certified.refines_reached_assumed assumed
    numberReplay? ns
  expectNone do
    copy ``below.certified.refines_reached_assumed assumed
    copy ``below.certified.refines (ns ++ `refines)
    numberReplay? ns
  -- An application of the rule to fewer arguments.
  let refines := ns ++ `refines
  expect (ns ++ `refines_tags) s!"the proof of {refines}" do
    copy ``bounded.certified.typed_reached_assumed (ns ++ `typed_reached_assumed)
    let some proof := (← getConstInfo ``bounded.certified.refines).value? true | throwError "no proof"
    let part := mkAppN proof.getAppFn proof.getAppArgs.pop
    state refines (← inferType part) part
    headerReplay? ns
  let image := ns ++ `refines_array_image
  expect image s!"{refines}" do
    restate ``below.certified.refines refines
    arrayImage? refines image
  expect (ns ++ `refines_graph) s!"{refines}" do
    restate ``below.certified.refines refines
    graphProof? refines (← getConstInfo refines).type
  -- The head of a claim without the arguments.
  let some head := DropsInitialClaim.reachedHeads.head? | throwError "no head"
  let reached := ns ++ `refines_reached
  expect reached s!"{refines}" (DropsInitialClaim.addReached noHooks refines reached (mkConst head))

-- The claims of a function with closures over all worlds of closures.
run_elab do
  let ns := other `worlds
  let refines := ns ++ `refines
  -- The ordinary route can certify twice before the counted route. Request the
  -- same counted source as addBeside so this check exercises that precise claim.
  let scope := ns ++ `counted
  let record := mkConst ``twice.certified.record
  discard <| define (scope ++ `record) record
  if let .error why ← (RouteEverywhere.buildClosures ``twice scope (← evalRecording ``twice.certified.record)).run then
    throwError "{why.phase}: {why.reason}"
  let source := scope ++ `refines
  unless (← RouteEverywhere.closureSource? source) == some source do throwError "no closure source"
  expect (ns ++ `refines_over_worlds) s!"{refines}" do
    restate source refines
    RouteEverywhere.closureSource? refines
  expectNone (RouteEverywhere.closureSource? ``twice.certified.refines)
  expectNone (RouteEverywhere.closureSource? ``below.certified.refines)
  -- The rows of the report for what a claim assumes about closures.
  expect refines "the hypothesis on the runs of closures" do
    restate ``twice.certified.refines refines
    closureRunRows [("refines", refines)] none
  expectNone (closureRunRows [("refines", ``twice.certified.refines)] none)

-- The claims after the initializers of once cells.
run_elab do
  let source := ``Std.Time.Month.instOfNatOrdinal._aux_1
  let f := other `cells
  let ns := f ++ `certified
  let reached := ns ++ `refines_reached
  let refines := ns ++ `refines
  let recording ← evalRecording (source ++ `certified ++ `record)
  let .ok evaluation := evaluate Config.lp64InlineClosure recording | throwError "no evaluation"
  let some index := evaluation.definitions.findIdx? (·.declaration.name == source) | throwError "no definition"
  let some members := Module.members? evaluation index (alone := true) | throwError "no members"
  let reads := (CountedRoute.readsOf recording evaluation members).cells
  if reads.isEmpty then throwError "no once cell"
  let context : Module.Context :=
    { f, evaluation, members, recordE := mkConst (ns ++ `record), evaluationE := default, validE := default
      checksE := default, evaluationBits := default, evaluationBitsEq := default }
  let cells := ns ++ `refines_initial_cells
  let missing ← entriesOf (ContractCells.addCounted noHooks context reads #[] [] default)
  unless missing == [(cells, s!"there is no {reached}")] do throwError "{missing}"
  expect cells s!"{reached}" do
    restateCells (source ++ `certified ++ `refines_reached) reached
    ContractCells.addCounted noHooks context reads #[] [] default
  expect cells s!"{reached}" do
    restateCells (source ++ `certified ++ `refines_reached) reached
    NestedCells.add noHooks context recording true none #[] reads
  expect cells s!"{refines}" do
    restateCells (source ++ `certified ++ `refines) refines
    NestedCells.addOnce noHooks context recording true none #[] reads
  expect (ns ++ `refines_initial_closed) s!"{refines}" do
    restateCells (source ++ `certified ++ `refines) refines
    ContractCells.add noHooks context reads default

end CertiLeanTest.Certify.OtherForms
