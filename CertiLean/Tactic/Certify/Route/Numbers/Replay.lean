/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Rows.Inline.OfNat
public import CertiLean.EndToEnd.Closing.Route.RunStatic
public import CertiLean.Tactic.Certify.Route.Numbers.Source

/-! # Replaying numeric initializers in dependency order

Only a checked two-let conversion changes the primitive rule. All other
bodies use the ordinary interpreter and closed-call semantics. The final
table and the state transitions are shared with the ordinary replay.
-/

@[expose] public section

namespace CertiLean.EndToEnd.NumberInit

open Lean Lean.Compiler.LCNF CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit SourceValue)
open CertiLean.EmitC
open CellReplay CellReplay.Stored

/-- Recognize the entire initializer, including its data dependencies. -/
def cast? : Code .impure → Option Cast
  | .let a (.let b (.return c)) =>
    match a.value, b.value with
    | .fap cell xs, .fap f ys =>
      match xs.toList, ys.toList with
      | [], [.fvar x] =>
        match CompCert.V318.Concrete.Runtime.Contract.OfNat.kinds.find?
            (fun k => k.ofIntName == f || k.ofNatName true == f) with
        | some kind =>
          let q := Cast.mk cell kind (kind.ofIntName == f)
          if f = q.name ∧ x.name = a.fvarId.name ∧ c.name = b.fvarId.name then some q else none
        | none => none
      | _, _ => none
    | _, _ => none
  | _ => none

/-- Recognition never drops a call or changes the returned variable. -/
theorem cast?_sound {code : Code .impure} {q : Cast} (h : cast? code = some q) :
    q.Body code := by
  unfold cast? at h
  split at h <;> try contradiction
  rename_i a b c
  split at h <;> try contradiction
  rename_i cell xs f ys first second
  split at h <;> try contradiction
  rename_i x xsEq ysEq
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  rename_i ok
  obtain ⟨named, xEq, cEq⟩ := ok
  cases h
  have equal {a b : FVarId} (eq : a.name = b.name) : a = b := by
    cases a; cases b; exact congrArg FVarId.mk eq
  obtain rfl := equal xEq
  obtain rfl := equal cEq
  obtain rfl : xs = #[] := Array.toList_inj.mp xsEq
  obtain rfl : ys = #[.fvar a.fvarId] := Array.toList_inj.mp ysEq
  exact ⟨a, b, rfl, first, second.trans
    (congrArg (fun n => LetValue.fap n #[.fvar a.fvarId] : Name → LetValue .impure) named)⟩

/-- Each recognized conversion uses the primitive for a cached number.
All earlier bindings remain governed by the original cell semantics. -/
def machine (u : CellUnit) (stored : Name → Option Value) : Primitives :=
  match cast? u.code with
  | some q => q.prims stored
  | none => ((Source.Model.routePrims u.externs u.smallTags).withWarmCells stored).closeCalls u.calls

/-- Executions of the generated source bodies in order. The source operation
for a conversion is fixed by its syntax, independently of the returned value. -/
inductive Run (value : Name → Value) :
    List CellUnit → State → State → Prop
  | nil {s} : Run value [] s s
  | cons {u : CellUnit} {rest s last marked t}
      (source : Exec (model (machine u (Closing.tablesStored u.pointers u.cells value))) .empty
        (Source.Model.enter s) u.code (.returned (value u.cell.1) last))
      (mark : MarkCell (value u.cell.1) (Source.Model.leave s last) marked)
      (later : Run value rest marked t) : Run value (u :: rest) s t

variable {σ : Type} [Stored σ]

/-- Replay the conversion without changing the heap, and delegate all
ordinary calls to the existing evaluator at the same fuel. -/
def evaluate (fuel : Nat) : Evaluator σ := fun u stored s =>
  match cast? u.code with
  | some q => (q.eval stored (view s)).map (s, ·)
  | none => body u stored (invoke u stored (max fuel u.calls.length)) s u.code

/-- Each replayed step returns its recorded result in the source semantics
and carries the marked state to the next body. -/
theorem source {fuel : Nat} {s t : σ} {units : List CellUnit} {value : Name → Value}
    (runs : Replayed (evaluate fuel) value units s t) :
    Run value units (view s) (view t) := by
  induction runs with
  | nil => exact .nil
  | @cons u _ s last _ _ ran mark _ ih =>
    rw [view_leave] at mark
    unfold evaluate at ran
    split at ran
    · rename_i q recognized
      obtain ⟨v, found, eq⟩ := Option.map_eq_some_iff.mp ran
      cases eq
      rw [view_enter] at found mark
      have eval : q.eval (Closing.tablesStored u.pointers u.cells value) (view s) =
          some (value u.cell.1) := found
      obtain ⟨_, execution, same⟩ := Cast.eval_sound (cast?_sound recognized) eval
      refine .cons (by rw [machine, recognized]; exact execution) ?_ ih
      rw [same]
      exact mark
    · rename_i ordinary
      have execution := body_sound (invoke_sound _) ran
      rw [view_enter] at execution
      exact .cons (by rw [machine, ordinary]; exact execution) mark ih

/-- Replay from the exact source heap and static addresses of the plan. -/
noncomputable def check (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (fuel : Nat) (units : List CellUnit) : Bool :=
  (runWith (evaluate fuel) fuel (names.map Prod.fst) (plan.value items names)
    (Cached.ofState plan.state) units).isSome

/-- The checked replay produces an actual terminating source execution from
the initial state with every static pointer at its prescribed address. -/
theorem check_sound {plan : StaticPlan} {items : List Surface.ExternalItem}
    {names : List (Name × String)} {fuel : Nat} {units : List CellUnit}
    (checked : check plan items names fuel units = true) :
    ∃ (value : Name → Value) (final : State),
      (∀ p ∈ (plan.statics items names).pointers,
        value p.1 = .heap ((plan.statics items names).address p.1)) ∧
      Run value units plan.state final := by
  obtain ⟨⟨value, final⟩, ran⟩ := Option.isSome_iff_exists.mp checked
  obtain ⟨kept, runs⟩ := runWith_sound ran
  refine ⟨value, _, ?_, source runs⟩
  intro p mem
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp mem
  exact kept entry.1 (List.mem_map_of_mem inside)

end CertiLean.EndToEnd.NumberInit
