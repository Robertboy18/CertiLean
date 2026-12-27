/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Closed

import all Lean.Compiler.LCNF.Basic

/-!
# Weakest preconditions for terminating runs

`WP rt J s c Q`: the code `c`, run from `s` in the join environment `J`, has a terminating run
whose result and final state satisfy `Q`. The rules below build the run one instruction at a time;
they are stated for every runtime model and every join environment (join points use them under
the environments `Source.JoinSummary` quantifies over). A body proof of `Source.Step` uses them at
`withCall rt R` for the call relation `R` it is given.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source

variable {rt : RuntimeModel} {J : JoinEnv} {Q : rt.Value → rt.State → Prop}

/-- `c` run from `s` in `J` terminates with a result and state satisfying `Q`. -/
def WP (rt : RuntimeModel) (J : JoinEnv) (s : rt.State) (c : Code .impure)
    (Q : rt.Value → rt.State → Prop) : Prop :=
  ∃ r s', Exec rt J s c (.returned r s') ∧ Q r s'

/-- A binding: evaluate the bound value, write it, continue. -/
theorem wp_let {x : FVarId} {nm : Name} {ty : Expr} {e : LetValue .impure} {k : Code .impure}
    {s s' : rt.State} {v : rt.Value} (he : EvalLet rt s ty e s' v)
    (hk : WP rt J (rt.write s' x v) k Q) : WP rt J s (.let ⟨x, nm, ty, e⟩ k) Q := by
  obtain ⟨r, s'', hk, hq⟩ := hk
  exact ⟨r, s'', .letStep he hk, hq⟩

/-- A literal binding: evaluate the literal, write it, continue. -/
theorem wp_let_lit {x : FVarId} {nm : Name} {ty : Expr} {l : LitValue} {k : Code .impure}
    {s s' : rt.State} {v : rt.Value} (hl : rt.literal l s s' v)
    (hk : WP rt J (rt.write s' x v) k Q) : WP rt J s (.let ⟨x, nm, ty, .lit l⟩ k) Q :=
  wp_let (.literal hl) hk

/-- A full application: evaluate the arguments, call, write the result, continue. -/
theorem wp_let_fap {x : FVarId} {nm : Name} {ty : Expr} {f : Name} {args : Array (Arg .impure)}
    {k : Code .impure} {s s' : rt.State} {vs : List rt.Value} {v : rt.Value}
    (ha : EvalArgs rt s args.toList vs) (hc : rt.call f vs s s' v)
    (hk : WP rt J (rt.write s' x v) k Q) : WP rt J s (.let ⟨x, nm, ty, .fap f args⟩ k) Q :=
  wp_let (.fullApply ha hc) hk

/-- A case split: read the discriminant, take its tag, run the selected alternative. -/
theorem wp_cases {tn : Name} {ty : Expr} {d : FVarId} {alts : Array (Alt .impure)}
    {body : Code .impure} {s : rt.State} {v : rt.Value} {t : Nat}
    (hd : rt.read s d = some v) (ht : rt.tag v s = some t)
    (hsel : selectAlt? t alts.toList = some body) (hb : WP rt J s body Q) :
    WP rt J s (.cases ⟨tn, ty, d, alts⟩) Q := by
  obtain ⟨r, s', he, hq⟩ := hb
  exact ⟨r, s', .cases (cases := ⟨tn, ty, d, alts⟩) hd ht hsel he, hq⟩

/-- A return of a bound variable. -/
theorem wp_return {x : FVarId} {s : rt.State} {v : rt.Value} (hx : rt.read s x = some v)
    (hq : Q v s) : WP rt J s (.return x) Q := ⟨v, s, .return hx, hq⟩

end CertiLean.Source
