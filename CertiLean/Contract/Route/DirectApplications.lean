/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Route.Apply
public import CertiLean.Simulation.Concrete.Closure.DirectWith

/-! # Direct closure applications in a counted caller

A counted route supplies the allocation law for closures. Combine it
with preservation of the root frame to discharge every direct call.
-/

@[expose] public section
namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.EmitC

variable {program : CheckedProgram} {base runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {code : Name → Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {reserved : Block → Prop}
    {rootMemory : Memory.State} {returnType : Expr}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}

/-- The usual allocation law of a partial application suffices on the
source heap. The extended closure relation gives the new block. -/
theorem KeepsClosureAllocation.prefix
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsClosureAllocation code good) : KeepsPrefixAllocation code good := by
  intro _ _ a s _ _ f n xs rel preserve closures short held
  exact keeps rel rfl a.extend_extends preserve.frontierMonotone
    (fun _ _ lookup => preserve.agrees _ (rel.heapBlockValid lookup))
    ⟨_, _, _, rfl, by omega, closures _ _ _ _ _ (s.allocateClosure_lookup f n xs) rfl⟩ held

variable {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {call : Name → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop} {scalars : Bool}

private theorem both
    {law : (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) → Prop}
    {other : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (first : law good) (second : law other) :
    ∀ premise ∈ [good, other], law premise := by
  intro premise member
  rcases List.mem_cons.mp member with rfl | member
  · exact first
  · obtain rfl := List.mem_singleton.mp member
    exact second

/-- The caller predicate and root frame are kept at each application,
including every intermediate result that receives excess arguments. -/
theorem CalleesRunWith.directApplicationsInFrame
    (callees : CalleesRunWith program base ids code call
      [good, RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation])
    (keeps : KeepsRouteStep scalars ids code good)
    (reads : ∀ f xs s t v, call f xs s t v → ∀ id, t.read id = s.read id)
    (pointers : ∀ f, ∃ b o, code f = .pointer b o) (bound : Nat) :
    CountedApplicationsRefineWith (directApplicationRuntime program base bound) ids code
      (DirectApplications call bound) 0
      [good, RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals
        rootAllocation] :=
  countedDirectApplicationsWith callees reads pointers
    (both (law := KeepsPrefixAllocation code) keeps.closure.prefix
      RootFrame.WarmWithin.keepsPrefixAllocation)
    (both (law := KeepsIncrementZero) keeps.increment RootFrame.WarmWithin.keepsIncrementZero)
    (both (law := KeepsDecrement) keeps.decrement RootFrame.WarmWithin.keepsDecrement)
    (both (law := KeepsRelease) keeps.release RootFrame.WarmWithin.keepsRelease) bound

/-- The contract used by the counted route at closure nodes. Agreement
with emitted symbols and representation of arbitrary supplied code
pointers are separate conditions on the same map. -/
theorem ClosureNodes.direct {context : Direct.Context}
    (callees : CalleesRunWith program base ids code call
      [good, RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation])
    (keeps : KeepsRouteStep scalars ids code good)
    (heap : ∀ ⦃a s m⦄, good a s m → EmbeddedClosureHeapRelation a.embedding code s.heap m)
    (reads : ∀ f xs s t v, call f xs s t v → ∀ id, t.read id = s.read id)
    (results : ∀ {f xs s t v}, call f xs s t v → v.IsObject)
    (pointers : ∀ f, ∃ b o, code f = .pointer b o)
    (symbols : CodePointers program context code) (bound : Nat) :
    ClosureNodes program (directApplicationRuntime program base bound) ids context code
      (DirectApplications call bound) 0 good
      (RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation) where
  closureHeap := heap
  codePointers := symbols
  applications := callees.directApplicationsInFrame keeps reads pointers bound
  resultsObjects := DirectApplications.isObject results

end CertiLean.CompCert.V318.Concrete.Runtime
