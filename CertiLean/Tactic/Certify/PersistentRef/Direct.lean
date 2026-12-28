/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.EndpointGraph
public import CertiLean.Tactic.Certify.PersistentRef.Full

/-! # First-order readers at every graph over a checked installation -/

@[expose] public section

namespace CertiLean.Tactic.Certify.PersistentRef.Scheduled

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.Source.Model (ForeignAnswers)

variable {input : Closing.Input} {file : CheckedTable.File input}
  {gives : ForeignAnswers} {codes : Name → Value} {asked : List Contract.Entry}
  {rt : MpzGhost → Runtime.Interface} {more : RouteNeeds}

/-- The complete source closed over its own recorded helpers. -/
noncomputable def prims (file : CheckedTable.File input) (gives : ForeignAnswers)
    (value : Name → SourceValue) :=
  (source file gives value (Source.Model.primsAt file.smallTags).applyClosure).closeCallsAt
    file.globals file.declarations

/-- At every caller graph, execute every returning run with both the
ordinary runtime tables and scheduled operations at persistent receivers. -/
theorem Valid.direct (valid : Valid file asked)
    (ready : RouteRuntime input.program rt (.tables gives) asked)
    (noApps : file.need.closures = false)
    (le : more.Extends file.need.toRouteNeeds) :
    (placed more codes input.program file.members file.module.statics file.module.cells).Implies
      (AfterCells.graphs file.need.toRouteNeeds codes input.program
        (fun w heap => runtime gives rt (MpzGhost.withMalloc w heap).headed)
        (prims file gives) input.function input.declaration input.code) := by
  intro value reserved w s m initial
  refine graphsWith (source := fun v => source file gives v
    (Source.Model.primsAt file.smallTags).applyClosure) le valid.noBytes ?_ initial
  intro typed entry heap
  exact valid.runMember (List.mem_map_of_mem (f := Closing.Input.declaration) valid.found)
    (valid.code ready value (MpzGhost.withMalloc entry heap).headed) valid.lookup typed (runtime_ready gives ready)
    ((CheckedTable.added ready (entries gives)).contracts _)
    (keepsSource ((Source.Model.routePrims_keepsInPlace _ _).withWarmCells _))
    (fun on => nomatch noApps.symm.trans on)

end CertiLean.Tactic.Certify.PersistentRef.Scheduled
