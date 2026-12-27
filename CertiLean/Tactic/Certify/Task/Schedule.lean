/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Task.Wrapper
public import CertiLean.Source.Claim.CallFamily
public import CertiLean.Tactic.Certify.Route.Others

/-!
# A task wrapper beside other threads

The inline claim describes the calling thread. For every interleaving of
the registered operation, run the same changes on the concrete memory
before and after that call. The scheduler condition is tested in the
entered state, where a predecessor may have changed since the first state.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.EmitC CertiLean.Runtime.Header.Inline

namespace Task.Start

open CertiLean.Source.Model (CallFamily ForeignAnswers Interleaving)

/-- The actual body run inside a concrete interleaving. -/
def executes (k : Start) (program : CheckedProgram) (runtime : Runtime.Interface) :
    Contract.Outcomes :=
  fun _ args m v out => CallReturns program runtime k.code.function args m out v

/-- The changes before the call may affect its input objects. The changes
after it may already give the new task its value. Every interleaving of
the registered operation where the manager takes the work has a matching Clight call
and the concrete changes required by `Contract.Follows`. -/
theorem follows {k : Start} {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {ghost book : MpzGhost} {base w : BlockAllocation} {codes : Lean.Name → Value}
    {gives : ForeignAnswers} {x : Interleaving} {m : Memory.State} {args : List Value}
    [book.headed.Route base] (framed : book.Framed)
    (within : k.code.In program) (layer : IsScalarRuntimeLayer.Includes runtime)
    (contracts : ContractLayer.IncludesOf k.code.contracts runtime ghost)
    (runs : x.Runs ((CallFamily.foreign k.op).OwnStep gives ()))
    (allowed : k.syncAllowed x.arguments x.entered)
    (relation : AllocationStateRelation ids reserved w x.first m)
    (held : Held codes book base w x.first m) (valid : ∀ b, reserved b → m.validBlock b)
    (related : w.ArgumentsRelation (presentBy k.code.dropped x.arguments) args)
    (casts : ArgumentsCasted program runtime m (k.code.function.parameters.map Prod.snd) args) :
    ∃ v out later, StepsTo (Held codes book base) ids reserved w m later x.last out ∧
      later.ValueRelation x.result v ∧
      Contract.Follows x (Held codes book base) ids w.embedding.toBlock k.code.dropped
        (k.executes program runtime) book.headed args m v out := by
  have survives : Contract.Survives book.headed (Held codes book base) :=
    (RouteTie.survives framed rfl).1
  obtain ⟨mid, entered, before, moves⟩ := survives relation held valid runs.enters
  have start := Contract.Represents.of_relation relation held related
  obtain ⟨work, p, n, u, shared, params, ready, nat, release, share, eq⟩ :=
    effect (of_registered allowed runs.step)
  change w.ArgumentsRelation (presentBy k.op.1.dropped x.arguments) args at related
  rw [params] at related
  obtain ⟨target, v, rfl, paired, priority⟩ := pair related
  obtain ⟨value, left, more, steps, result, ran⟩ :=
    returns framed within layer contracts before.relation before.tied
      (fun b h => before.frame.validBlock (valid b h))
      (.transport before.extension paired) (.transport before.extension priority)
      (inputs casts) ready nat release share eq
  have through := before.trans steps
  obtain ⟨last, out, after, changes⟩ := survives steps.relation steps.tied
    (fun b h => through.frame.validBlock (valid b h)) runs.leaves
  have names {earlier : BlockAllocation} (ext : earlier.Extends last) :
      Contract.Names last.embedding.toBlock earlier := fun _ h => ext.toBlock_eq h
  refine ⟨value, out, last, through.trans after, .transport after.extension result, start,
    last.embedding.toBlock, entered, left, ?_, moves _ (names (steps.extension.trans after.extension)),
    ran, ⟨more, steps.relation.withReserved (fun _ _ => False.elim),
      steps.tied, .cons result .nil, names after.extension⟩, ?_,
    changes _ (fun _ _ => rfl)⟩
  · intro a below
    exact names (through.extension.trans after.extension) a (relation.sourceNext_eq ▸ below)
  · intro a above below valid
    have fresh := steps.extension.fresh (before.relation.sourceNext_eq ▸ above)
      (steps.relation.sourceNext_eq ▸ below)
    rw [← after.extension.toBlock_eq (steps.relation.sourceNext_eq ▸ below)] at fresh
    unfold Memory.State.validBlock at valid
    rw [before.relation.targetNext_eq] at valid
    exact absurd valid (Nat.not_lt.mpr fresh)

end Task.Start
end CertiLean.Tactic.Header.Inline
