/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.ReturnFrame

/-!
# Source certificates for loops that return an accumulator

Every step acts on a loop frame. Calls are in tail position and must pass
the tracked constructor to the accumulator parameter. A fresh constructor
becomes the tracked value, independently of its fields' shapes.
-/
namespace CertiLean.CompCert.V318.Concrete.Runtime
open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime

/-- One accumulator position and two count budgets. Entry room covers the
loop iteration and the room the caller still needs after any exit. -/
structure ReturnLoop where
  decl : Decl .impure
  acc : FVarId
  entry : Nat
  budget : Nat

namespace ReturnLoop

/-- Source effects required at closure applications while the frame is live. -/
structure Effects (prim : Primitives) : Prop where
  keeps : ApplicationsKeepReady prim.applyClosure
  shapes : ApplicationsKeepFrameShapes prim.applyClosure
  counts : ApplicationsKeepCounts prim.applyClosure
  reads : ∀ {c vs s t v}, prim.applyClosure c vs s t v → ∀ x, t.read x = s.read x
  decrement : ∀ {v n c p o s t}, prim.decrement v n c p o s t → ReferenceDecrement v n c p o s t
  boxing : ∀ R, BoxingRefinement { prim with call := R }

/-- A successful exit transfers a constructor to the caller and preserves
the references it retained, along with its remaining increment budget. -/
def Post (loop : ReturnLoop) (frame : List Runtime.Value) (s : Runtime.State)
    (v : Runtime.Value) : Prop :=
  ArgumentsReady (v :: frame) s true ∧ CountsFit loop.budget s ∧ SpineConstructors [] s v

/-- The induction hypothesis for a recursive call. Its arguments must cover
the accumulator and be owned jointly with the frame. -/
def Call (loop : ReturnLoop) (name : Name) (vs : List Runtime.Value)
    (s t : Runtime.State) (v : Runtime.Value) : Prop :=
  name = loop.decl.name → ∀ frame, ArgumentsReady (vs ++ frame) s true →
    ParametersSpines [(loop.acc, [])] s loop.decl.params.toList vs →
    CountsFit loop.entry s → loop.Post frame t v

/-- A path under any relation whose recursive calls meet the induction
hypothesis and have enough entry room. -/
def Path (loop : ReturnLoop) (owned borrowed : List FVarId) (tag : FVarId)
    (room : Nat) (k : Code .impure) : Prop :=
  ∀ (prim : Primitives) (R : Source.CallRel (model prim)), Effects prim →
    (∀ name vs s t v, R name vs s t v → loop.Call name vs s t v ∧ CountsFit loop.entry s) →
    ∀ frame s t v, ReturnFrame frame owned borrowed tag room s →
      Exec (model { prim with call := R }) .empty s k (.returned v t) → loop.Post frame t v

namespace Path
variable {l : ReturnLoop} {o b : List FVarId} {x a : FVarId} {r : Nat}
  {d : LetDecl .impure} {k : Code .impure}

/-- Returning the tracked root consumes one occurrence. Unused references
may be dropped from the logical worklist by monotonicity. -/
theorem ret (mem : a ∈ o) (le : l.budget ≤ r) : l.Path o b a r (.return a) := by
  intro p R _ _ frame s t v h exec
  obtain ⟨w, read, eq⟩ := (Exec.return_iff _ _ _ _ _).mp exec
  obtain ⟨rfl, rfl⟩ := ExecResult.returned.inj eq
  refine ⟨⟨?_, h.locals.2.1, h.locals.2.2.1, h.locals.2.2.2.1⟩, h.counts.mono le,
    h.shape mem _ read⟩
  have ready := h.combined.perm (((List.perm_cons_erase mem).filterMap (Runtime.State.read t)).append_right frame)
  change Runtime.State.read t a = some (show Runtime.Value from v) at read
  rw [List.filterMap_cons_some read] at ready
  change ReleaseReady _ ((_ : Runtime.Value) :: (_ ++ frame)) true at ready
  exact ready.sub (List.Sublist.cons_cons _ (List.sublist_append_right _ _)).count_le

/-- Ordinary and known-size releases both give synchronous release traces. -/
theorem drop (c : Bool) (objs : Option Nat) (mem : x ∈ o)
    (tail : l.Path (o.erase x) [] a r k) : l.Path o b a r (.dec x 1 c false objs k) := by
  intro p R effects calls frame s t v h exec
  obtain ⟨w, u, read, step, next⟩ := (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp exec
  have dec : ReferenceDecrement w 1 c false objs s u := effects.decrement step
  have release : ∃ rest, SynchronousRelease [w] s rest u := by
    cases objs with
    | none => exact ⟨[], dec.release_of_unknown⟩
    | some n =>
      exact dec.exists_release_of_known
        (fun _ eq => h.locals.1.releaseReady mem (by rw [← eq]; exact read)) h.locals.2.1
  obtain ⟨_, run⟩ := release
  exact tail p R effects calls _ _ _ _ (h.release mem read run) next

/-- A copy of a live local costs exactly its increment count. -/
theorem inc (n : Nat) (c : Bool) (live : x ∈ o ∨ x ∈ b) (other : x.name ≠ a.name)
    (tail : l.Path (List.replicate n x ++ o) b a r k) :
    l.Path o b a (r + n) (.inc x n c false k) := by
  intro p R effects calls frame s t v h exec
  obtain ⟨w, u, read, step, next⟩ := (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp exec
  exact tail p R effects calls _ _ _ _ (h.increment live (fun eq => other (congrArg FVarId.name eq)) read step) next

/-- A projected field borrows from its live parent. -/
theorem project (i : Nat) (eq : d.value = .oproj i x) (live : x ∈ o ∨ x ∈ b)
    (fresh : ∀ y ∈ o, y.name ≠ d.fvarId.name)
    (tail : l.Path o (d.fvarId :: b) a r k) : l.Path o b a r (.let d k) := by
  intro p R effects calls frame s t v h exec
  obtain ⟨u, w, ev, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp exec
  rw [eq] at ev
  obtain ⟨obj, read, proj⟩ := (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp ev
  have step : ObjectProjection i obj s u w := proj
  have same : u = s := by cases step; rfl
  subst u
  exact tail p R effects calls _ _ _ _ (h.write fresh (h.locals.projection live read step fresh)) next

/-- Unboxing a comparison gives a scalar and preserves the worklist. -/
theorem unbox (eq : d.value = .unbox x) (fresh : ∀ y ∈ o, y.name ≠ d.fvarId.name)
    (tail : l.Path o b a r k) : l.Path o b a r (.let d k) := by
  intro p R effects calls frame s t v h exec
  obtain ⟨u, w, ev, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp exec
  rw [eq] at ev
  obtain ⟨rfl, scalar⟩ := unboxLet_unnamed (effects.boxing R) ev
  exact tail p R effects calls _ _ _ _ (h.write fresh (h.locals.write fresh scalar)) next

/-- The actual discriminant selects one of the checked paths. -/
theorem branch (cs : Cases .impure)
    (arms : ∀ alt ∈ cs.alts.toList, l.Path o b a r alt.getCode) : l.Path o b a r (.cases cs) := by
  intro p R effects calls frame s t v h exec
  obtain ⟨_, _, _, _, _, selected, next⟩ := (Exec.cases_iff _ _ _ _ _).mp exec
  obtain ⟨alt, mem, rfl⟩ := selectAlt?_mem selected
  exact arms alt mem p R effects calls _ _ _ _ h next

/-- The new accumulator owns the fields moved into its constructor. -/
theorem pack {info : CtorInfo} {args : Array (Arg .impure)} {fields rest : List FVarId}
    (eq : d.value = .ctor info args) (ref : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (vars : args.toList = fields.map Arg.fvar) (perm : o.Perm (fields ++ rest))
    (fresh : ∀ y ∈ rest, y.name ≠ d.fvarId.name) (small : 1 + r < 2 ^ 31)
    (tail : l.Path (d.fvarId :: rest) b d.fvarId r k) : l.Path o b a r (.let d k) := by
  intro p R effects calls frame s t v h exec
  obtain ⟨u, w, ev, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp exec
  rw [eq] at ev
  obtain ⟨vs, eval, alloc⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).mp ev
  rw [vars] at eval
  have pair := ConstructorAllocation.allocate_of_reference ref alloc
  have first := congrArg Prod.fst pair
  have second := congrArg Prod.snd pair
  change _ = u at first
  change _ = w at second
  subst u w
  exact tail p R effects calls _ _ _ _
    (h.constructorStep (info := info) perm (EvalArgs.filterMap_read eval).symm fresh small) next

/-- The application contract covers the unconsumed roots. Its count law
preserves all remaining room, including room reserved for the caller. -/
theorem applyClosure {args : Array (Arg .impure)} {fields rest : List FVarId}
    (eq : d.value = .fvar x args) (vars : args.toList = fields.map Arg.fvar)
    (perm : o.Perm (x :: fields ++ rest)) (fresh : ∀ y ∈ rest, y.name ≠ d.fvarId.name)
    (other : d.fvarId.name ≠ a.name) (small : 1 + r < 2 ^ 31)
    (tail : l.Path (d.fvarId :: rest) [] a r k) : l.Path o b a r (.let d k) := by
  intro p R effects calls frame s t v h exec
  obtain ⟨u, w, ev, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp exec
  rw [eq] at ev
  obtain ⟨fn, vs, read, eval, step⟩ := ev.closureApply_inv
  rw [vars] at eval
  have fit : CountsFit r u := by
    intro address obj lookup
    rcases effects.counts step address obj lookup with ⟨old, found, keep⟩ | ⟨_, single⟩
    · exact keep _ (h.counts _ _ found)
    · rw [single]; exact small
  exact tail p R effects calls _ _ _ _
    (h.application effects.keeps effects.shapes perm read (EvalArgs.filterMap_read eval).symm
      step (effects.reads step) fresh (fun eq => other (congrArg FVarId.name eq)) fit) next

/-- The recursive call receives an owned argument list and the constructor
at its designated position. Its result goes straight to the caller. -/
theorem restart {args : Array (Arg .impure)}
    (eq : d.value = .fap l.decl.name args) (mem : a ∈ o)
    (passed : spinesPassed [(l.acc, [])] [(a, [])] (o ++ b) l.decl.params.toList args.toList = true)
    (moved : movedArguments o args.toList = true) :
    l.Path o b a r (.let d (.return d.fvarId)) := by
  intro p R _ calls frame s t v h exec
  obtain ⟨u, w, ev, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp exec
  rw [eq] at ev
  obtain ⟨vs, eval, step⟩ := Source.evalLet_fap_inv ev
  obtain ⟨z, read, returned⟩ := (Exec.return_iff _ _ _ _ _).mp next
  obtain ⟨rfl, rfl⟩ := ExecResult.returned.inj returned
  have same : w = v := Option.some.inj ((Runtime.State.read_write_self u d.fvarId w).symm.trans read)
  subst v
  obtain ⟨ih, fits⟩ := calls _ _ _ _ _ step
  have live : LiveSpines [(a, [])] o b s := by
    intro y indices m _
    cases List.mem_singleton.mp m
    exact h.shape mem
  have owned : ArgumentsReady ((show List Runtime.Value from vs) ++ frame) s true := by
    refine ⟨h.combined.sub ?_, h.locals.2.1, h.locals.2.2.1, h.locals.2.2.2.1⟩
    intro val
    rw [List.count_append, List.count_append]
    exact Nat.add_le_add_right (count_le_of_movedArguments (inst := (instBEqOfDecidableEq : BEq Runtime.Value)) eval moved val) _
  obtain ⟨ready, count, tag⟩ := ih rfl frame owned (.of_spinesPassed live eval passed) fits
  exact ⟨ready.of_heap_eq rfl rfl, count.of_heap_eq rfl, tag.of_heap_eq (by rfl)⟩

end Path
end ReturnLoop
end CertiLean.CompCert.V318.Concrete.Runtime
