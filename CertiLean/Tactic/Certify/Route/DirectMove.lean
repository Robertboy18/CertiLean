/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.Direct
import CertiLean.Simulation.Concrete.Data.ApplicationTower

/-! # Reuse of existing callback certificates with direct closure applications

The old layers run their callees one layer down. Replacing those layers
by the direct runtime preserves every such step, at any return bound.
In particular the callback proofs of a world still discharge the corresponding
premise of the direct claim.
-/

@[expose] public section
namespace CertiLean.EndToEnd

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer
open CertiLean.EmitC

variable {program : CheckedProgram}

/-- The prefix and returned-closure layers keep every property preserved
by extending the available external calls. -/
private theorem directApplicationRuntime_of_extend {base : Runtime.Interface}
    {holds : Runtime.Interface → Prop}
    (lift : ∀ {rt : Runtime.Interface} added, holds rt → holds (externalUnion rt added))
    (initial : holds (extend program base)) (bound : Nat) :
    holds (directApplicationRuntime program base bound) := by
  induction bound with
  | zero => exact lift _ (lift _ initial)
  | succ _ ih => exact lift _ ih

/-- Lift a property of an ordinary nested application runtime to the
direct runtime at the same nesting depth. The trace type and empty
trace stay fixed in every extension. -/
theorem directRouteBase_of_nested {base : MpzGhost → Runtime.Interface}
    {depth : Nat} {ghost : MpzGhost} {holds : Runtime.Interface → Prop}
    (lift : ∀ {rt : Runtime.Interface}
      (other : Clight.ExternalFunction → List Value → Memory.State → rt.Trace →
        Value → Memory.State → Prop),
      (∀ {e a m t v later}, rt.externalCall e a m t v later → other e a m t v later) →
        holds rt → holds (rt.withExternalCall other))
    (initial : holds (nestedRouteBase program base depth ghost)) (bound : Nat) :
    holds (directRouteBase program base bound depth ghost) := by
  induction depth generalizing holds with
  | zero => exact initial
  | succ d ih =>
    refine directApplicationRuntime_of_extend (holds := holds)
      (fun {rt} added => lift (rt := rt) (externalUnion rt added).externalCall Or.inl) ?_ bound
    refine ih (holds := fun rt => holds (extend program rt)) ?_ initial
    intro rt other sub
    refine lift (rt := extend program rt)
      (extend program (rt.withExternalCall other)).externalCall ?_
    intro e a m t v later called
    exact called.elim (fun old => .inl (sub old)) fun call => .inr (call.mono sub)

/-- Every callback proved at the ordinary nesting depth still runs
at that depth in the direct runtime. The proof preserves the original
code map, entry heap, counted tie and every caller frame. -/
theorem RouteForeignClosuresAt.direct {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {codes : Name → Value} {built : List Name}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {call : SourceCalls} {depth : Nat}
    (foreign : RouteForeignClosuresAt need base program ids codes built warm call depth)
    (bound : Nat) :
    RouteForeignDirect need base program ids codes built warm call bound depth where
  keeps := foreign.keeps
  objects := foreign.objects
  runs entry heap := by
    refine directRouteBase_of_nested
      (holds := fun rt => Closing.CalleesRunWithin program rt ids codes
        (fun f xs s t v => f ∉ built ∧ call f xs s t v)
        (RouteTie need codes (RouteStrings program) (MpzGhost.withMalloc entry heap).headed entry)
        warm) ?_ (foreign.runs entry heap) bound
    intro rt other sub runs name xs s t v called frame reserved rootMemory result locals world
    obtain ⟨function, found, typed, run⟩ :=
      runs called frame reserved rootMemory result locals world
    refine ⟨function, found, typed, ?_⟩
    intro reserved allocation memory arguments relation counts closures premises valid related
    obtain ⟨out, finalMemory, finalAllocation, traces, steps, rest⟩ :=
      run reserved allocation memory arguments relation counts closures premises valid related
    exact ⟨out, finalMemory, finalAllocation, traces,
      Steps.ofRuntimeExtension (base := rt) (externalCall := other) sub steps, rest⟩

end CertiLean.EndToEnd
