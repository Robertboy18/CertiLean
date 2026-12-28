/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Scalar.PushTie
public import CertiLean.Tactic.Certify.Table.Closing

/-!
# The external call of a binary64 append

Any emitted call whose declaration and C symbol match this table, with both
arguments present, simulates the corresponding scalar step. The heap invariant
after the call suffices for the next append or scalar read.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ScalarPush

open Lean Lean.Compiler.LCNF
open CertiLean.EmitC.Simulation
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLean.Source.Model (CallTable)
open CertiLean.Source.Model.ScalarPush (Step)
open Contract (floatArrayPushEntry)

/-- The owned array and the unboxed value both reach C. -/
def floatTable : CallTable Unit where
  name _ := ``FloatArray.push
  symbol _ := floatArrayPushEntry.spec.name
  dropped _ := [false, false]
  Step _ := Step .float
  name_inj _ := Subsingleton.elim _ _

/-- The usual counted route plus layout facts for writable scalar arrays. -/
def Invariant (need : RouteConfig) (code : Name → Value) (strings : Prop)
    (ghost : MpzGhost) (base a : BlockAllocation) (s : CertiLean.Runtime.State)
    (m : Memory.State) : Prop :=
  RouteTie need code strings ghost base a s m ∧ Storage .float a s m

variable {need : RouteConfig} {code : Name → Value} {strings : Prop} {base : BlockAllocation}

/-- The actual registered binary64 call matches every source push.
The arguments come from the caller's current embedding. Nothing here
selects a numeric address or imposes a finiteness condition on a double. -/
theorem floatRun {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {vs : List CertiLean.Runtime.Value} {v : CertiLean.Runtime.Value}
    {typed : CertiLean.Runtime.Value → Prop}
    {s t : CertiLean.Runtime.State}
    (reads : need.floats = true) (framed : ghost.Framed)
    (included : ContractLayer.IncludesOf [Contract.floatArrayPushEntry] runtime ghost)
    (step : Step .float vs s t v) (result : typed v) :
    ExternalCallRunAt (WithCounts 0 (Invariant need code strings ghost base)) program runtime ids Contract.floatArrayPushEntry.external
      Contract.floatArrayPushEntry.spec.arguments typed vs s t v := by
  intro reserved a m args rel held res related _
  have ok := held.2.2.writable held.1 (held.2.1.floatArrays reads)
  obtain ⟨_, _, _, call, ext, kept, world, frame, value, agree⟩ := run rel res ok step related
  exact ⟨_, _, _, _, included.exact (show Contract.floatArrayPushEntry ∈
    [Contract.floatArrayPushEntry] from .head _) call, ext, kept, world,
    ⟨frame.counts held.1, route framed rel ext kept.frontierMonotone world.sourceWellFormed
      held.2.1 (frame.ready ok) step related agree, frame.storage held.2.2⟩, value, result⟩

/-- For every checked caller, resolve its actual external definition and run
it at the caller's current allocation. The closure hypothesis allows recursive
callers. No hypothesis specifies the result of the external. -/
theorem calls {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {context : Direct.Context} {caller : Clight.Function}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (reads : need.floats = true) (framed : ghost.Framed)
    (nodup : (definitions.map Prod.fst).Nodup)
    (lookup : functionAt definitions
      (LP64ClightContext.sourceIdentifier "lean_float_array_push") = some floatArrayPushEntry.fundef)
    (included : ContractLayer.IncludesOf [floatArrayPushEntry] runtime ghost)
    (closed : ∀ f args s t v, R f args s t v →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        (primitives.withTable floatTable).call Source.Model.enter Source.Model.leave f args s t v) :
    TableCallsRefineAt floatTable (WithCounts 0 (Invariant need code strings ghost base))
      program runtime ids P primitives context caller R (definitions := definitions) := by
  refine TableCallsRefineAt.of_runs (q := primitives) (fun _ => floatArrayPushEntry.fundef)
    (fun _ => floatArrayPushEntry.spec.arguments) (fun _ => ⟨_, _, rfl⟩)
    (fun _ _ _ _ _ step => Step.reads step) (fun _ _ _ _ _ => id) ?_ closed ?_
  · intro op identifier fundef resolves member
    obtain rfl := Option.some.inj resolves.symm
    exact Option.some.inj ((functionAt_of_mem nodup member).symm.trans lookup)
  · intro op _ _ _ _ typed vs s t v step result
    rw [presentBy_eq_self (show ∀ d ∈ floatTable.dropped op, d = false from by
      change ∀ d ∈ [false, false], d = false
      simp)]
    exact (floatRun reads framed included step result).fundefCallRunAt _ _

end CertiLean.Tactic.Certify.ScalarPush
