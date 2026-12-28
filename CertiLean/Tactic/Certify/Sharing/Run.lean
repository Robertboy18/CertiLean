/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Sharing.Table

/-!
# Refinement of the sharing external

The concrete call rule uses the same closure runtime for all four
methods. The caller's whole memory relation survives each method.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Sharing

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge
open CertiLean.Source.Model (Answer)

variable {ids : ProjectionHeaderClight.Identifiers}
  {program : CheckedProgram} {target callbacks : Runtime.Interface}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {ghost : MpzGhost} {apply : CheckedTable.Application}

/-- Inclusion of the independently specified concrete operation,
with the actual target words and the callback's post-state. -/
def Includes (ids : ProjectionHeaderClight.Identifiers)
    (target callbacks : Runtime.Interface) (ghost : MpzGhost) : Prop :=
  ∀ ⦃args m r t⦄, (entry ids callbacks).rule ghost args m r t →
    target.externalCall (entry ids callbacks).external args m target.emptyTrace r t

/-- Related arguments initialize corresponding registers, including
the borrowed StateFactory. -/
private theorem initial {w : BlockAllocation} {tc old a u v x}
    (factory : w.ValueRelation tc u) (state : w.ValueRelation old v)
    (arg : w.ValueRelation a x) : ∀ i, w.ValueRelation (start tc old a i) (start u v x i)
  | 0 => factory
  | 1 => state
  | _ + 2 => arg

/-- The returned pair is a new object, and its contents agree with the
source at the final allocation, including aliases into the old heap. -/
theorem runFor {action : Action SourceValue CertiLean.Runtime.State}
    (runtime : Includes ids target callbacks ghost)
    (ops : Simulates ids good action (TargetOp ids ghost callbacks))
    {args s t v} {typed : SourceValue → Prop} (step : Invoke action args s t v)
    (type : typed v) :
    FundefCallRunAt good program target ids (entry ids callbacks).fundef
      (entry ids callbacks).spec.arguments typed
      (presentBy [true, false, false, false] args) s t v := by
  apply ExternalCallRunAt.fundefCallRunAt
  intro reserved w m words rel held live related _
  obtain ⟨_, tc, old, a, rfl, body, r, u, valid, trace, pack⟩ := step
  change w.ArgumentsRelation [tc, old, a] words at related
  cases related with
  | cons factory tail =>
    cases tail with
    | cons state tail =>
      cases tail with
      | cons arg tail =>
        cases tail
        obtain ⟨_, _, out, bodyRun, more, values⟩ :=
          trace.simulate ops rel held live (initial factory state arg)
        obtain ⟨_, _, _, make, last, output⟩ := ops pack more.relation more.tied
          (fun b h => more.frame.validBlock (live b h))
          (.cons (values 9) (.cons (values 13) .nil))
        have both := more.trans last
        exact ⟨_, _, _, _, runtime ⟨_, _, _, rfl, body, out, _, valid, bodyRun, make⟩,
          both.extension, both.frame, both.relation, both.tied, output, type⟩

/-- Execute a trace at the ordinary callback invariant. -/
theorem run (runtime : Includes ids target callbacks ghost)
    (ops : Simulates ids good (SourceOp apply) (TargetOp ids ghost callbacks))
    {args s t v} {typed : SourceValue → Prop} (step : Step apply args s t v)
    (type : typed v) :
    FundefCallRunAt good program target ids (entry ids callbacks).fundef
      (entry ids callbacks).spec.arguments typed
      (presentBy [true, false, false, false] args) s t v :=
  runFor runtime ops step type

end CertiLean.CompCert.V318.Concrete.Runtime.Sharing
