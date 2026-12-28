/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.PersistentRef.Generate
import CertiLean.Tactic.Certify.PersistentRef.Inclusion
import CertiLean.Tactic.Certify.LiveRoot.Retains
import CertiLeanCertify.ClosureSection
import Init.Data.Random
import CertiLean.Tactic.Certify.Imported
import CertiLean.Tactic.Certify.Counted.Route
import CertiLean.Tactic.Certify.Route.Module
import CertiLean.Tactic.Axioms
import CertiLean.EndToEnd.Closing.Route.CellReplay

/-!
# Positive execution of the recorded seed setter

The actual source body calls the recorded `mkStdGen`, exchanges the result
into a persistent cell, drops the old value and returns unit. Replay the
ordinary instructions with the existing evaluator and insert the persistent
reference rule for the exchange.
-/

namespace CertiLeanTest.Certify.Seed

section
open Lean Lean.Elab Lean.Meta Lean.Compiler.LCNF
open CertiLean.Tactic.Certify CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

open CertiLeanCertify

/-- Check the declarations and emit the persistent-reader theorem. -/
private def checkReader (f : Name) (ns : Name) : TermElabM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? f | throwError "no module"
  let modName := env.header.moduleNames[idx.toNat]!
  let some path ← Imported.source? modName | throwError "no source path"
  let (inner, msgs) ← Imported.elaborate modName (env.getModulePackageByIdx? idx) path (← IO.FS.readFile path)
  if msgs.hasErrors then throwError "source failed"
  let (recording, _) ← (withOptions (fun _ => Lean.Elab.async.set {} false) do
    let links ← CertiLean.Tactic.Decide.linkRecordedSection (ClosureSection.direct f)
      f Once.maxLinkedDeclarations env (2 * Once.maxLinkedDeclarations)
    if links.cut then throwError "truncated recording"
    let full ← recordingFor #[f]
    let part := ClosureSection.select? (← getEnv) f full (2 * Once.maxLinkedDeclarations) true
    return part.getD full).run (← readThe Core.Context) { env := inner }
  let .ok e := evaluate CertiLean.EndToEnd.Config.lp64InlineClosure recording
    | throwError "evaluation failed"
  let some i := e.definitions.findIdx? (·.declaration.name == f)
    | throwError "missing declaration"
  let members := CountedRoute.membersOf e i
  if let .error bad ← (addRecorded recording (ns ++ `record)).run then
    throwError "recording {bad.phase} {bad.reason}"
  let checked ← (Forward.checkMembers f ns "persistent reader" e members
    fun hooks _ ctx input => do
      discard <| TableRoute.addPersistentReader hooks ctx (ns ++ `persistent) recording input).run
  match checked with
  | .ok _ => pure ()
  | .error bad => throwError "{f} {bad.phase} {bad.reason}"

run_cmd Command.liftTermElabM do
  checkReader ``IO.setRandSeed `CertiLeanTest.Certify.Seed.SeedRecorded
  checkReader ``IO.rand `CertiLeanTest.Certify.Seed.RandRecorded

#assert_axioms SeedRecorded.persistent.runs RandRecorded.persistent.runs

end

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Tactic.Certify CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit ParametersTyped)
open CertiLean.Runtime CertiLean.Source CertiLean.Source.Model.PersistentRef

open CertiLean.EndToEnd.LiveRoot

/-- Use the ordinary runtime tables and all schedules in the same checked file. -/
private noncomputable abbrev ordinaryTables {input : Closing.Input}
    (file : CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable.File input)
    (gives : Model.ForeignAnswers) (value : Name → Value) :=
  model (scheduled gives file.smallTags (file.stored value) file.globals file.declarations
    Model.prims.applyClosure)

/-- The recorded getter has no ordinary scheduled step on the persistent slot. -/
theorem noOrdinaryRead {gives : Model.ForeignAnswers} {value : Name → Value} {s : State}
    {joins : JoinEnv} {r : ExecResult (ordinaryTables RandRecorded.persistent.checkedFile gives value)}
    (below : s.HeapBelowNext) :
    ¬ Exec (ordinaryTables RandRecorded.persistent.checkedFile gives value)
      joins s RandRecorded.input.code r := by
  refine Blocked.read (name := ``IO.stdGenRef) (v := value ``IO.stdGenRef)
    rfl rfl (by decide +kernel) ?_ below
  exact Blocked.get (by decide +kernel) rfl

/-- The helper and unit constructor leave the receiver persistent up to the swap. -/
theorem noOrdinarySwap {gives : Model.ForeignAnswers} {value : Name → Value} {s : State}
    {joins : JoinEnv} {r : ExecResult (ordinaryTables SeedRecorded.persistent.checkedFile gives value)}
    (below : s.HeapBelowNext) :
    ¬ Exec (ordinaryTables SeedRecorded.persistent.checkedFile gives value)
      joins s SeedRecorded.input.code r := by
  refine Blocked.read (name := ``IO.stdGenRef) (v := value ``IO.stdGenRef)
    rfl rfl (by decide +kernel) ?_ below
  refine Blocked.before (by decide +kernel) ?_ ?_
  · exact Retains.call (DelFree.of_bodies (fuel := 48) rfl) (by decide +kernel)
  · refine Blocked.before (by decide +kernel) Retains.constructor ?_
    exact Blocked.swap (by decide +kernel) rfl

#assert_axioms noOrdinaryRead noOrdinarySwap

open CertiLean.Tactic.Certify.PersistentRef
open CellReplay

section

variable {input : Closing.Input} (file : CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable.File input) (values : Name → Value)

/-- Replay ordinary assignments using the same static table and recorded calls. -/
noncomputable def ordinary : CellUnit where
  -- The replay machine never reads the unused initializer label or identifiers.
  cell := (input.declaration.name, input.declaration.type, .one, .one)
  code := input.code
  calls := file.declarations
  pointers := file.module.statics
  cells := file.module.cells
  smallTags := file.smallTags

noncomputable abbrev before := machineAt (ordinary file) file.globals (file.stored values)
noncomputable abbrev after := model (prims file values)
noncomputable abbrev callees := invokeAt (σ := State) (ordinary file) file.globals (file.stored values) 1
noncomputable abbrev assignOld := assignAt (ordinary file) file.globals (file.stored values)
  (callees file values)

/-- All ordinary calls are retained under the persistent-call table. -/
theorem liftCall (f : Name) (vs : List Value) (s t : State) (v : Value)
    (called : (before file values).call f vs s t v) : (after file values).call f vs s t v := by
  exact closedCall_mono
    (rt := model ((CellReplay.layer (ordinary file) (file.stored values)).withPartialApply file.globals))
    (source file values).call
    (P := file.declarations) (prim := (CellReplay.layer (ordinary file) (file.stored values)).call)
    (wider := (source file values).call) (enter := Model.enter) (leave := Model.leave)
    (fun _ _ _ _ _ h => .inl h) called

/-- A direct exchange at a full persistent reference. -/
noncomputable def exchange (s : State) (d : LetDecl .impure) : Option (State × Value) := do
  let .fap f args _ := d.value | none
  if f = table.name .swap then
    let [_, _, .heap a, x, _] ← Readback.evalArgs? (after file values) s args.toList | none
    run? 5 a (.swap x) s
  else none

/-- A returning exchange follows the emitted external call. -/
theorem exchange_sound {s t : State} {d : LetDecl .impure} {v : Value}
    (h : exchange file values s d = some (t, v)) :
    EvalLet (after file values) s d.type d.value t v := by
  unfold exchange at h
  split at h <;> try contradiction
  rename_i eq
  split at h <;> try contradiction
  rename_i named
  obtain ⟨_, args, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i σ α a x world
  rw [eq]
  refine .fullApply (Readback.evalArgs?_sound args) ?_
  apply closedCall_prim (rt := model ((source file values).withPartialApply file.globals))
    (P := file.declarations) (prim := (source file values).call)
    (enter := Model.enter) (leave := Model.leave)
  exact .inr ⟨.swap, named.symm, a, .swap x, σ, α, world, rfl, rfl, run?_iff.mp ⟨5, h⟩⟩

/-- Replay a straight prefix of ordinary assignments and reference exchanges. -/
noncomputable def path : Nat → State → Code .impure → Option (State × Value)
  | n + 1, s, .let d k =>
    Option.bind (match exchange file values s d with
      | some x => some x
      | none => assignOld file values s d) fun (t, v) =>
    path n (t.write d.fvarId v) k
  | _, s, code => bodyAt (ordinary file) file.globals (file.stored values) (callees file values) s code

/-- Successful replay executes the entire recorded source code. -/
theorem path_sound {n : Nat} {s t : State} {v : Value} {code : Code .impure}
    (h : path file values n s code = some (t, v)) :
    Exec (after file values) .empty s code (.returned v t) := by
  have done {x : State} {c : Code .impure}
      (run : bodyAt (ordinary file) file.globals (file.stored values) (callees file values) x c =
        some (t, v)) : Exec (after file values) .empty x c (.returned v t) :=
    exec_mono (rt := before file values) (liftCall file values)
      (bodyAt_sound (invokeAt_sound 1) run)
  induction n generalizing s code with
  | zero => exact done h
  | succ n ih =>
    cases code <;> try exact done h
    rename_i d k
    rw [path] at h
    obtain ⟨⟨u, val⟩, taken, more⟩ := Option.bind_eq_some_iff.mp h
    have assign : EvalLet (after file values) s d.type d.value u val := by
      split at taken
      next found => cases taken; exact exchange_sound file values found
      next =>
        exact evalLet_mono (rt := before file values) (liftCall file values)
          (assignAt_sound (invokeAt_sound 1) taken)
    exact .letStep assign (ih (s := u.write d.fvarId val) (code := k) more)

end

/-- Published reference to the persistent pair (1,1). -/
private def entry : State where
  locals := fun _ => none
  heap
    | 0 => some ⟨⟨.uncounted, 253, 0⟩, .ref (some (.heap 1))⟩
    | 1 => some ⟨⟨.uncounted, 0, 2⟩, .constructor [.tagged 1, .tagged 1] [] []⟩
    | _ => none
  next := 2

private def args : List Value := [.tagged 7, .erased]
private def values : Name → Value := fun _ => .heap 0
noncomputable abbrev f := SeedRecorded.persistent.checkedFile
noncomputable abbrev rt := after f values
noncomputable abbrev bind := bindParams rt SeedRecorded.input.declaration.params.toList args (Model.enter entry)
noncomputable abbrev initial : State := bind.get (by rfl)
noncomputable abbrev result := path f values 4 initial SeedRecorded.input.code

noncomputable abbrev last : State := (result.get (by rfl)).1

/-- On an actual pre-existing persistent StdGen, seed seven stores (8,1) in the published slot. -/
theorem seed : ParametersTyped SeedRecorded.input.declaration.params.toList args ∧
    ∃ bound t : State,
    bindParams rt SeedRecorded.input.declaration.params.toList args (Model.enter entry) = some bound ∧
    Exec rt .empty bound SeedRecorded.input.code (.returned .erased t) ∧
    t.heap 0 = some ⟨⟨.uncounted, 253, 0⟩, .ref (some (.heap 2))⟩ ∧
    t.heap 2 = some ⟨⟨.multiThreaded 1, 0, 2⟩, .constructor [.tagged 8, .tagged 1] [] []⟩ := by
  refine ⟨.cons (.tagged _ _ rfl) (.cons (.tagged _ _ rfl) .nil),
    initial, last, rfl, path_sound f values (n := 4) ?_, rfl, rfl⟩
  rfl

#assert_axioms seed

/-- The positive run is an execution of the scheduled source itself.
With no other thread acting, the setter returns unit and publishes (8,1). -/
theorem scheduledSeed :
    let machine := model (Scheduled.prims f .none values)
    ∃ bound t : State,
      ParametersTyped SeedRecorded.input.declaration.params.toList args ∧
      bindParams machine SeedRecorded.input.declaration.params.toList args (Model.enter entry) = some bound ∧
      Exec machine .empty bound SeedRecorded.input.code (.returned .erased t) ∧
      t.heap 0 = some ⟨⟨.uncounted, 253, 0⟩, .ref (some (.heap 2))⟩ ∧
      t.heap 2 = some ⟨⟨.multiThreaded 1, 0, 2⟩, .constructor [.tagged 8, .tagged 1] [] []⟩ := by
  obtain ⟨typed, bound, t, entered, ran, slot, fields⟩ := seed
  exact ⟨bound, t, typed, entered, Scheduled.isolatedRuns (fun _ _ => id) ran, slot, fields⟩

#assert_axioms scheduledSeed

end CertiLeanTest.Certify.Seed
