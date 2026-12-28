/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Publication.Supplied

/-! # A registered global and its IO initializer

The C entry is the registered initialization function. Its recorded
impure body starts after the checked dependency calls. Every returning
execution has a corresponding Clight call. For byte replies and errors
the concrete execution also determines what happens to the global.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IOPublication.Supplier

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model

/-- Actual startup followed by the supplier of this global. The caller
provides neither an initialized cell nor a memory layout. The first
conjunct covers every modeled return, including non-scalar results.
The second proves how the checked replies supply arbitrary readers. -/
def Initializes (f : Supplier) (key : Name × String) : Prop :=
  (∀ gives base, RouteRuntime f.input.program base (.tables gives) f.asked →
    ∃ value s, InitializersRun value (f.units gives) f.plan.state s ∧
      ∀ codes final v,
        Exec (CertiLean.Runtime.model (f.primitives gives value)) .empty (f.initial s)
          f.input.code (.returned v final) →
        Started f.input key base f.plan f.names (f.units gives) (f.order gives)
          f.inits value s (Source.Model.leave s final) v
          (BuiltMemory f.need codes f.input.program (f.warm value))) ∧
  ∀ accept, f.Accepts key accept → f.Supplies key accept

/-- Replay the dependencies once for all returns of this IO action.
The binding of its erased world parameter accounts for the empty C
argument list. The slot remains reserved across the whole call. -/
theorem Checked.initializes {f : Supplier} {key : Name × String}
    (ok : f.Checked key) : f.Initializes key := by
  refine ⟨?_, fun _ => ok.supplies⟩
  intro gives base runtime
  obtain ⟨value, s, same, initialized, _⟩ := ok.tables gives
  refine ⟨value, s, initialized, ?_⟩
  intro codes final v ran
  apply (ok.ready gives base runtime).call (codes := codes) ok.le ok.empty same initialized
  intro typed
  have call := ok.built gives base runtime value typed codes _ _ _ _ _ ok.typed
    (ok.boundAt gives value s) ran
  rw [ok.omitted] at call
  exact call.mono (fun pre => pre.1) (fun post => post)

end CertiLean.EndToEnd.IOPublication.Supplier
