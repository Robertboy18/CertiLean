/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Internal

/-!
# Applying closures in checked files

If a file applies only closures supplied by the caller, the counted route's
usual condition on their code suffices. This includes closures reachable
from external roots, such as methods of a thread-local stream. In particular,
the source result of an application remains the result obtained by its code.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

open CertiLean.EndToEnd

namespace CheckedTable

namespace File

variable {input : Closing.Input} {file : File input}
  {value : Name → SourceValue} {gives : Source.Model.ForeignAnswers}
  {entry : BlockAllocation} {heap : CertiLean.Runtime.Heap}
  {codes : Name → Value} {baseRuntime : MpzGhost → Runtime.Interface}
  {calls : SourceCalls} {depth : Nat}

/-- The callback obligation at one arbitrary nesting depth. Every closure
function applied by this file, including one stored at an external root,
must be in the linked program and have the ordinary counted call proof. -/
abbrev Callbacks (file : File input) (value : Name → SourceValue)
    (baseRuntime : MpzGhost → Runtime.Interface) (codes : Name → Value)
    (calls : SourceCalls) (depth : Nat) :=
  RouteForeignClosuresAt file.need baseRuntime input.program
    Program.GeneratedMainInlineHeader.identifiers.projection codes [] (file.warm value) calls depth

/-- The matched applications of the supplied code use the actual application
runtime over the runtime of that code. The proof includes preservation of
the warm memory and the tie of each calling frame. -/
theorem Applications.ofCallbacks (callbacks : file.Callbacks value baseRuntime codes calls depth)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap) :
    file.Applications value
      (nestedRouteBase input.program baseRuntime (depth + 1) (MpzGhost.withMalloc entry heap).headed)
      (MatchedApplyClosure calls) codes entry heap := by
  intro enabled callee _ eq reserved rootMemory targetLocals rootAllocation
  have step := RouteTie.step (need := file.need) (code := codes)
    (strings := RouteStrings input.program) (entry := entry)
    (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
    (MpzGhost.withMalloc_framed entry heap).headed
  refine {
    closureHeap := fun _ _ _ held => held.closureHeap (by rw [enabled]; exact Bool.or_true _)
    codePointers := .directContext callee (eq ▸ pointers)
    applications := CalleesRunWith.applicationsInFrame
      (fun _ _ _ _ _ called =>
        callbacks.runs entry heap ⟨List.not_mem_nil, called⟩ _ reserved rootMemory
          callee.declaration.type targetLocals rootAllocation)
      (fun _ _ _ _ _ called fvarId => by
        simp only [CertiLean.Runtime.State.read, (callbacks.keeps called).1.1])
      step.increment step.decrement step.release
    resultsObjects := ?_ }
  intro closure args state later result applied
  obtain ⟨_, _, _, _, called⟩ := applied.called
  exact callbacks.objects called

/-- All ordinary primitive operations, warm reads and matched applications
preserve the facts used by the source in-place checks. -/
theorem inPlace (callbacks : file.Callbacks value baseRuntime codes calls depth) :
    (((Source.Model.routePrims (.tables gives) file.smallTags).withWarmCells
      (file.stored value)).withApplyClosure (MatchedApplyClosure calls)).KeepsInPlace :=
  ((Source.Model.routePrims_keepsInPlace _ _).withWarmCells _).withApplyClosure callbacks.keeps

end File

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
