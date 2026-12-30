/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Callbacks

/-! # Nesting process helpers and external callbacks -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EndToEnd CertiLean.EndToEnd.Closing
open CertiLean.Source.Model (ForeignAnswers)
open CertiLean.Source.Model.Process
open CertiLean.Source.Model.FixedTask (Slots)

local notation "ids" => Program.GeneratedMainInlineHeader.identifiers.projection

variable {input member : Closing.Input} {file : CheckedTable.File input}
  {value : Name → SourceValue} {cls : Classes} {slots : Slots} {gives : ForeignAnswers}
  {initial : BlockAllocation} {heap : CertiLean.Runtime.Heap} {codes : Name → Value}
  {base : MpzGhost → Runtime.Interface} {strings : Prop} {ordinary : List Contract.Entry}
  {built : List Name} {depth : Nat}

variable {calls : Nat → SourceCalls}

/-- Install the checked helpers and the outside callbacks at every
smaller depth. Keep the recorded process, wait and scheduler primitives. -/
noncomputable def applying (file : CheckedTable.File input) (cls : Classes)
    (slots : Slots) (value : Name → SourceValue) (gives : ForeignAnswers)
    (built : List Name) (calls : Nat → SourceCalls) (depth : Nat) :=
  let p := source file cls slots value gives
  p.withApplyClosure (MatchedApplyClosure
    (gradedCalls p file.globals file.declarations built calls depth))

/-- Every process step preserves the placement of the caller's objects. -/
theorem source_keeps (file : CheckedTable.File input) (cls : Classes)
    (slots : Slots) (value : Name → SourceValue) (gives : ForeignAnswers) :
    (source file cls slots value gives).KeepsInPlace :=
  CheckedTable.keepsInPlace ((Source.Model.routePrims_keepsInPlace _ _).withWarmCells _)
    (fun _ _ _ _ _ step => (actionFrame step).2.2)

/-- Prove each call through a checked partial application by induction
on the depth. Keep the entry allocation and its task slots fixed through
the induction. Outside calls supply no runs for the checked names. -/
theorem WithCallbacks.graded (v : WithCallbacks file member ordinary built strings)
    (typed : file.TypedCells value)
    (ready : RouteRuntime input.program base (.tables gives) (ordinary ++ entries cls slots gives))
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (registered : FixedTask.Registered slots initial)
    (callbacks : ∀ n ≤ depth, Callbacks file slots value base codes built strings (calls n) n) :
    CalleesRunWithin input.program
      (nestedRouteBase input.program base depth (MpzGhost.withMalloc initial heap).headed)
      ids codes (gradedCalls (source file cls slots value gives)
        file.globals file.declarations built calls depth)
      (invariant slots file codes initial heap strings) (file.warm value) := by
  have keeps := fun n (le : n ≤ depth) =>
    keepInPlace_gradedCalls (globals := file.globals) (P := file.declarations)
      (built := built) (source_keeps file cls slots value gives)
      fun i h => (callbacks i (Nat.le_trans h le)).keeps
  refine calleesRun_gradedCalls (ι := Unit)
    (tablesWarm_transport _ _ _ _ _) (tablesWarm_mono _ _ _ _ _)
    (good := fun _ => invariant slots file codes initial heap strings)
    (fun _ _ _ _ held => held.1.closureHeap (by rw [v.enabled]; exact Bool.or_true _))
    (runtimes := fun _ n => nestedRouteBase input.program base n
      (MpzGhost.withMalloc initial heap).headed)
    (fun _ n => nestedRouteBase_silent ready.silent n _) (v.checked codes pointers)
    (fun n le _ => (callbacks n le).runs initial heap registered) ?_ ()
  intro n lt runs i decl found _ body isCode fn lookup args s t result call
  obtain ⟨params, bound, final, binding, execution, rfl⟩ := call
  have le := Nat.le_of_lt lt
  exact v.usingCalls typed ready pointers registered (keeps n le)
    (fun _ _ _ _ _ h => gradedCalls_results
      (fun lower h {_ _ _ _ _} => (callbacks lower (Nat.le_trans h le)).objects) h)
    (runs i) found isCode lookup args s bound result final params binding execution

/-- Run the entry member with all its nested partial applications
checked against the file's own function and code-pointer maps. -/
theorem WithCallbacks.run (v : WithCallbacks file member ordinary built strings)
    (typed : file.TypedCells value)
    (registered : FixedTask.Registered slots initial)
    (ready : RouteRuntime input.program base (.tables gives) (ordinary ++ entries cls slots gives))
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (callbacks : ∀ n ≤ depth, Callbacks file slots value base codes built strings (calls n) n)
    (heap : CertiLean.Runtime.Heap) :
    file.WarmRun value
      (nestedRouteBase input.program base (depth + 1) (MpzGhost.withMalloc initial heap).headed)
      (applying file cls slots value gives built calls depth)
      (invariant slots file codes initial heap strings)
      member.function member.declaration member.code := by
  refine v.usingCalls typed ready pointers registered
    (keepInPlace_gradedCalls (source_keeps file cls slots value gives)
      fun n le => (callbacks n le).keeps)
    (fun _ _ _ _ _ step => gradedCalls_results (fun n le => (callbacks n le).objects) step)
    (v.graded typed ready pointers registered callbacks)
    (List.mem_map_of_mem (f := Closing.Input.declaration) v.found) ?_ v.lookup
  have checked := v.applied cls slots gives value (Source.Model.primsAt file.smallTags).applyClosure
    (ready.layers (MpzGhost.withMalloc initial heap).headed)
  obtain ⟨callee, same, _⟩ := checked member v.found
  unfold Closing.Input.code
  rw [← same, callee.value]

end CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess
