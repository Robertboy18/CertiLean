/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Array.Mark
public import CertiLean.Source.Claim.ArrayMarkCall
public import CertiLean.Tactic.Certify.Route.Tie

/-!
# Mark propagation on the ordinary array route

The C test reads the source carrier. The array table already proves that byte
is zero, so the operation can never reach the nonlinear copy or panic path.
In particular, it preserves every field needed by later reads and writes.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayMarkCall

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (ArrayMarkOp)
open CertiLean.Tactic.Header.Inline
open Contract.ArrayMark

/-- The state-preserving source step implements the actual Lean definition even
when the abstract header carries a mark. Neither array payload changes. -/
theorem within (op : ArrayMarkOp) : Step.Within op.Step (Linear.propagateMarkCalls .array) := by
  rintro _ _ _ _ wf ⟨t, u, a, b, rfl, ⟨_, _, _, _, ha, pa⟩, ⟨_, _, _, _, hb, pb⟩, rfl, rfl⟩
  obtain ⟨x, hx, -⟩ := Linear.exists_value .array wf ha (by rw [pa]; trivial)
  obtain ⟨y, hy, returns⟩ := Linear.exists_value .array wf hb (by rw [pb]; trivial)
  exact ⟨t, _, rfl, u, _, rfl, x, _, _, rfl, hx, y, _, _, rfl, hy, rfl, returns⟩

/-- The exact external declaration expected by the counted header. -/
def callee (_ : ArrayMarkOp) : Clight.Fundef :=
  entry.fundef

/-- The definition lookup checked for every emitted program. -/
def Externals (program : CheckedProgram) : Prop :=
  ∀ op : ArrayMarkOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

/-- The read-only branch preserves any extra invariant, including
facts about persistent blocks. Both arrays may denote the same address. -/
theorem refinesAt {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {strings : Prop} {ids : ProjectionHeaderClight.Identifiers}
    (reads : ∀ {w s m}, good w s m → @ArrayCall.ReadTie .constant strings w s m)
    {op : ArrayMarkOp} {vs s t r} (step : op.Step vs s t r) :
    RuleRefines good ids Call (presentBy op.dropped vs) s t r := by
  obtain ⟨α, β, src, dst, rfl, source, target, rfl, rfl⟩ := step
  intro _ alloc m words relation tied _ related
  have clear {a} (held : ArrayMarkOp.ArrayAt t a) : Clear m (alloc.embedding a) := by
    obtain ⟨o, n, c, xs, found, payload⟩ := held
    obtain ⟨_, block, -⟩ := (reads tied).1 a o n c xs found payload
    exact ⟨relation.heapBlockValid found, n, c, block.1⟩
  change alloc.ArgumentsRelation [.heap src, .heap dst] words at related
  rcases related with _ | ⟨sp, _ | ⟨dp, _ | _⟩⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp sp
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp dp
  exact ⟨_, _, _, returns (clear source) (clear target), .refl relation tied, dp⟩

/-- The counted call and its result require neither a fresh block nor a unique
owner. The original tie, counts, memory and allocation survive unchanged. -/
theorem refines {need : RouteConfig} {code : Lean.Name → Value} {strings : Prop}
    {ghost : MpzGhost} {first : BlockAllocation} {ids : ProjectionHeaderClight.Identifiers}
    (arrays : need.arrays = true) {op : ArrayMarkOp} {vs s t r} (step : op.Step vs s t r) :
    RuleRefines (WithCounts 0 (RouteTie need code strings ghost first)) ids Call
      (presentBy op.dropped vs) s t r :=
  refinesAt (fun tie => tie.2.reads arrays) step

end CertiLean.Tactic.Certify.ArrayMarkCall
