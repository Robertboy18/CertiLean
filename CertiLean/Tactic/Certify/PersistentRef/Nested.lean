/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.Graded
public import CertiLean.Tactic.Certify.PersistentRef.Direct

/-! # Calling a scheduled reader with closure arguments -/

@[expose] public section

namespace CertiLean.Tactic.Certify.PersistentRef.Scheduled

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EndToEnd CertiLean.EndToEnd.Closing
open CertiLean.Source.Model (ForeignAnswers)

variable {input : Closing.Input} {file : CheckedTable.File input}
  {gives : ForeignAnswers} {codes : Name → Value} {asked : List Contract.Entry}
  {rt : MpzGhost → Runtime.Interface} {built : List Name} {more : RouteNeeds}

/-- Exactly the file's checked declarations and the caller's supplied
closure relations at every smaller depth, with both reference rules. -/
noncomputable def applying (file : CheckedTable.File input) (gives : ForeignAnswers)
    (built : List Name) (calls : Nat → SourceCalls) (depth : Nat) (value : Name → SourceValue) :=
  let prims := original file gives value
  prims.withApplyClosure (MatchedApplyClosure
    (gradedCalls prims file.globals file.declarations built calls depth))

/-- An application through an unchecked code pointer requires a run
which preserves the slot facts. The call depth is universally quantified. -/
def nestedGraphs (file : CheckedTable.File input) (gives : ForeignAnswers)
    (rt : MpzGhost → Runtime.Interface) (codes : Name → Value) (built : List Name) : AfterCells :=
  fun value reserved w s m =>
    ∀ calls depth, (∀ n ≤ depth, Callbacks file value (runtime gives rt) codes built (calls n) n) →
      AfterCells.graphs file.need.toRouteNeeds codes input.program
        (fun entry heap => nestedRouteBase input.program (runtime gives rt) (depth + 1)
          (MpzGhost.withMalloc entry heap).headed)
        (fun v => (applying file gives built calls depth v).closeCallsAt file.globals file.declarations)
        input.function input.declaration input.code value reserved w s m

/-- Start the recorded reader at each caller graph. The checked closure
members use the same code map as its warm table. -/
theorem Valid.nested (valid : Valid file asked)
    (ready : RouteRuntime input.program rt (.tables gives) asked)
    (closures : file.need.closures = true)
    (le : more.Extends file.need.toRouteNeeds)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (checked : BuiltCode input.program Runtime.Interface.empty file.functions file.declarations codes built) :
    (placed more codes input.program file.members file.module.statics file.module.cells).Implies
      (nestedGraphs file gives rt codes built) := by
  intro value reserved w s m initial calls depth callbacks
  refine graphsWith (source := applying file gives built calls depth) le valid.noBytes ?_ initial
  intro typed entry heap
  have safe : (original file gives value).KeepsInPlace :=
    keepsSource ((Source.Model.routePrims_keepsInPlace _ _).withWarmCells _)
  exact valid.usingCalls typed ready pointers
    (keepInPlace_gradedCalls safe fun n le => (callbacks n le).keeps)
    (fun _ _ _ _ _ step => gradedCalls_results (fun n le => (callbacks n le).objects) step)
    (valid.graded typed ready pointers closures checked callbacks entry heap)
    (List.mem_map_of_mem (f := Closing.Input.declaration) valid.found)
    (valid.code ready value (MpzGhost.withMalloc entry heap).headed) valid.lookup

end CertiLean.Tactic.Certify.PersistentRef.Scheduled
