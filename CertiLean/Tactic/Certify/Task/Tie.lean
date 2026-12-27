/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Rows.Inline.TaskSource
public import CertiLean.Tactic.Certify.Route.Tie

/-!
# The caller's heap at a task start

Use the parts of the counted route for a call that releases objects and
hands work to another thread. The code map and the MPZ layout belong to
the caller. Neither is an argument to the external scheduler.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.EmitC CertiLean.Runtime.Header.Inline

namespace Task.Start

/-- A release, the traversal of the submitted work, and the parts that
survive the actions of other threads. -/
def needs : RouteConfig where
  drops := true
  closures := false
  tags := false
  scalars := false
  arrays := false
  cells := true
  tasks := true

/-- The ordinary representation of a caller on the counted route. -/
abbrev Held (codes : Lean.Name → Value) (ghost : MpzGhost) (base : BlockAllocation) :=
  WithCounts 0 (RouteTie needs codes True ghost.headed base)

/-- Witnesses for the caller's closure and MPZ representations are fixed
throughout a run. The runtime contracts here read neither representation. -/
def Shared (w : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) : Prop :=
  ∃ codes ghost base, MpzGhost.Framed ghost ∧ ghost.headed.Route base ∧
    RouteTie needs codes True ghost.headed base w s m

/-- Reference counts and the layout of objects traversed by the runtime. -/
def tied : Tie := fun _ _ => WithCounts 0 Shared

end Task.Start
end CertiLean.Tactic.Header.Inline
