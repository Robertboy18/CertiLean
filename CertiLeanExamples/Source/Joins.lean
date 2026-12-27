/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.WP

/-!
# Join-point summaries

`Exec.jump` runs a join body in the join environment of the jump site. `JoinSummary` therefore
quantifies over every environment that agrees with the definition-site environment on the outer
join points only. The join point itself is not outer, so a summary of a body that jumps to itself
cannot be proved: non-recursion follows from the statement. The guard rejects such bodies
(`Program.JoinScoped`, a field of `Program.WF`): an accepted join point jumps only to the join
points around its definition, and no `jp` after it rebinds their names, so the environment of
every jump site agrees with the definition site on them (inserting a join point that is not
outer keeps the outer ones). Summaries are built in dependency order (`wp_jp`, `wp_jmp`);
`Corpus.JpEx` uses one.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source

variable {rt : RuntimeModel}

/-- A summary of the join point `decl` defined in `J` whose body may jump only to the join
points in `outer`: from arguments and a state satisfying `Pre`, the body runs to `Q`. -/
def JoinSummary (rt : RuntimeModel) (J : JoinEnv) (outer : FVarId → Prop)
    (decl : FunDecl .impure) (Pre : List rt.Value → rt.State → Prop)
    (Q : rt.Value → rt.State → Prop) : Prop :=
  ∀ J' : JoinEnv, (∀ y, outer y → J' y = J y) → ∀ vs s, Pre vs s →
    ∃ s', bindParams rt decl.params.toList vs s = some s' ∧ WP rt J' s' decl.value Q

/-- A join-point declaration: run the body with the join point bound. -/
theorem wp_jp {J : JoinEnv} {s : rt.State} {decl : FunDecl .impure} {k : Code .impure}
    {Q : rt.Value → rt.State → Prop} (hk : WP rt (J.insert decl) s k Q) :
    WP rt J s (.jp decl k) Q := by
  obtain ⟨r, s', he, hq⟩ := hk
  exact ⟨r, s', .joinPoint he, hq⟩

/-- A jump to a join point whose summary holds at the arguments. -/
theorem wp_jmp {J J' : JoinEnv} {outer : FVarId → Prop} {x : FVarId} {decl : FunDecl .impure}
    {args : Array (Arg .impure)} {vs : List rt.Value} {s : rt.State}
    {Pre : List rt.Value → rt.State → Prop} {Q : rt.Value → rt.State → Prop}
    (hJ : J' x = some decl) (hsum : JoinSummary rt J outer decl Pre Q)
    (hagree : ∀ y, outer y → J' y = J y)
    (hargs : EvalArgs rt s args.toList vs) (hpre : Pre vs s) :
    WP rt J' s (.jmp x args) Q := by
  obtain ⟨s', hb, r, s'', he, hq⟩ := hsum J' hagree vs s hpre
  exact ⟨r, s'', .jump hJ hargs hb he, hq⟩

end CertiLean.Source
