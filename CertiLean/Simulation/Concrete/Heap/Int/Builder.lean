/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.LeafCheck
public import CertiLean.Simulation.Concrete.Heap.RetainedSuffix

/-!
# Ownership and increment room at arithmetic constructor calls

A straight-line builder reads borrowed statics and computes integer fields.
Each arithmetic result owns a reference, including the retained-input branch
of remainders by zero. The final allocation moves the references into the
constructor while preserving every caller token.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.Runtime CertiLean.Source.Ownership.Invariant
open CertiLean.Simulation.Concrete.Heap

namespace IntBuilder

/-- Ownership, count room and numeric payloads at the intermediate bindings. -/
structure Pending (owned : List FVarId) (frame : List Runtime.Value) (room : Nat)
    (s : Runtime.State) : Prop where
  leaf : LeafCovered (owned.filterMap s.read ++ frame) s
  fits : CountsFit room s
  big : s.DropsBig owned
  boxed : ∀ v ∈ owned.filterMap s.read, ∀ scalar, v ≠ .scalar scalar

variable {s t : Runtime.State} {v : Runtime.Value} {owned : List FVarId}
  {frame : List Runtime.Value} {room : Nat} {x : FVarId}

/-- Borrowed statics cannot shadow a local holding a computed field. -/
theorem Pending.borrow (h : Pending owned frame room s)
    (fresh : ∀ y ∈ owned, y.name ≠ x.name) :
    Pending owned frame room (s.write x v) := by
  have same := State.filterMap_read_write (state := s) (value := v) fresh
  refine ⟨?_, h.fits, h.big.write (fun _ mem eq => False.elim (fresh _ mem eq)), ?_⟩
  · rw [same]
    exact ⟨h.leaf.1.write _ _, h.leaf.2.1.write _ _, h.leaf.2.2⟩
  · rw [same]
    exact h.boxed

/-- One arithmetic operation can retain one input or allocate a fresh
big number. Both paths give a boxed result and preserve the prior tokens. -/
theorem Pending.arith {op : Source.Model.IntOp} {args : List Runtime.Value}
    (h : Pending owned frame (room + 1) s) (bound : 1 + room < 2 ^ 31)
    (fresh : ∀ y ∈ owned, y.name ≠ x.name)
    (step : Source.Model.Prim op.name args s t v) :
    Pending (x :: owned) frame room (t.write x v) := by
  have post : LeafCovered (v :: (owned.filterMap s.read ++ frame)) t ∧
      CountsFit room t ∧ ∀ scalar, v ≠ .scalar scalar := by
    obtain ⟨_, _, _, _, result⟩ := step.intArith_inv
    unfold Source.Model.IntOp.Result at result
    split at result
    · obtain ⟨rfl, inc⟩ := result
      refine ⟨h.leaf.increment inc ?_, h.fits.increment inc, fun _ => nofun⟩
      intro a obj n _ found single
      have fits := h.fits a obj found
      rw [single] at fits
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_left 1 room) n) fits
    · have leaf := result.leafCovered h.leaf
      have fits := h.fits.mono (Nat.le_add_right room 1)
      rcases result with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact ⟨leaf, fits, fun _ => nofun⟩
      · exact ⟨leaf, fits.allocate bound, fun _ => nofun⟩
  have reads : t.read = s.read := funext (step.frame h.leaf.1.below).2.2
  have same := State.filterMap_read_write (state := t) (value := v) fresh
  have old := (step.keepsBigBelow.dropsBig ⟨h.leaf.1.below, h.big⟩).2
  refine ⟨?_, post.2.1, ?_, ?_⟩
  · rw [List.filterMap_cons, State.read_write, ite_eq_left rfl, same, reads]
    exact ⟨post.1.1.write _ _, post.1.2.1.write _ _, post.1.2.2⟩
  · intro id mem addr read
    rw [State.read_write] at read
    split at read
    · exact step.bigAt h.leaf.1.below (Option.some.inj read)
    · exact old (List.mem_of_ne_of_mem (by intro eq; subst id; contradiction) mem) read
  · rw [List.filterMap_cons, State.read_write, ite_eq_left rfl, same, reads]
    intro value member
    rcases List.mem_cons.mp member with rfl | prev
    · exact post.2.2
    · exact h.boxed _ prev

/-- The constructor is exclusive and numeric. Its returned reference
and all of the caller's tokens are covered by the current heap counts. -/
structure Built (frame : List Runtime.Value) (room arity : Nat) (s : Runtime.State)
    (v : Runtime.Value) : Prop where
  numeric : s.NumericConstructor arity v
  leaf : LeafCovered (v :: frame) s
  fits : CountsFit room s

/-- Move the owned references to the object in argument order. The frame
still owns its tokens even when some addresses coincide with fields. -/
theorem Pending.finish {p : Primitives} {info : CtorInfo} {values : List Runtime.Value}
    (h : Pending owned frame room s) (bound : 1 + room < 2 ^ 31)
    (ref : info.isScalar = false)
    (eval : EvalArgs (model p) s (owned.reverse.map Arg.fvar) values)
    (alloc : ConstructorAllocation info values s t v) :
    Built frame room owned.length (t.write x v) v := by
  have big : s.BigValues values :=
    h.big.evalArgs (fun id mem => by simpa using mem) eval
  have numeric := numericConstructor_of_allocation ref big alloc x
  have size : values.length = owned.length := eval.length_eq.trans (by simp)
  rw [size] at numeric
  have order : (owned.filterMap s.read).Perm values := by
    rw [eval.filterMap_read]
    exact (List.reverse_perm owned).symm.filterMap _
  have present : ∀ y ∈ values, PresentValue s y := by
    intro y mem
    have prev := order.mem_iff.mpr mem
    cases y with
    | tagged => trivial
    | heap a => exact h.leaf.1.live a (List.mem_append_left _ prev)
    | scalar a => exact (h.boxed _ prev a rfl).elim
  have tokens := h.leaf.1.perm (order.append (List.Perm.refl frame))
  have later := Entry.allocateConstructor (front := []) (fields := values) (back := frame)
    tokens h.leaf.2.1 info
  have children := h.leaf.2.1.allocateConstructor present info
  have kind := State.KindHeap.allocateConstructor (kind := Payload.Leaf) h.leaf.2.2
    (fun _ _ _ => Or.inl ⟨_, _, _, rfl⟩) info values
  have count := h.fits.allocateConstructor bound info values
  simp only [ConstructorAllocation, ref, Bool.false_eq_true, ↓reduceIte] at alloc
  have value : v = .heap s.next := (congrArg Prod.snd alloc).symm
  rw [alloc] at later children kind count
  subst v
  exact ⟨numeric, ⟨later.write _ _, children.write _ _, kind⟩, count⟩

/-- A builder obtains each owned field from an integer operation. Other calls
must be outside the module and the primitive table, hence can only read a
stored constant. The final constructor consumes the fields in source order. -/
def check (P : List (Decl .impure)) (reads : List Name) (arity : Nat) (owned : List FVarId) :
    Code .impure → Bool
  | .let d next => match d.value with
    | .fap name _ =>
      decide (name ∉ P.map (·.name)) && owned.all (fun y => decide (y.name ≠ d.fvarId.name)) &&
        if name ∈ Source.Model.IntOp.names then
          decide (name ∉ reads ∧ owned.length < arity) &&
            check P reads arity (d.fvarId :: owned) next
        else decide (name ∉ Source.primNames) && check P reads arity owned next
    | .ctor info args => match next with
      | .return x =>
        !info.isScalar && decide (x.name = d.fvarId.name ∧ owned.length = arity) &&
          argumentLocals args.toList == some owned.reverse
      | _ => false
    | _ => false
  | _ => false

/-- For a call outside the declarations of the module, a non-primitive
name reads a static and an integer operation outside the static table runs
its ordinary source semantics. -/
def Calls (p : Primitives) (P : List (Decl .impure)) (reads : List Name) : Prop :=
  ∀ {f args s t v}, f ∉ P.map (·.name) → p.call f args s t v →
    (f ∉ Source.primNames → t = s) ∧ (f ∉ reads → Source.Model.Prim f args s t v)

/-- The room not spent by arithmetic calls passes to the caller. Each field
has a budget of one increment to cover the retained remainder case. -/
theorem sound {p : Primitives} {P : List (Decl .impure)} {reads : List Name} {arity : Nat}
    {s : (model p).State} {j : JoinEnv} {c : Code .impure} {result : ExecResult (model p)}
    (calls : Calls p P reads) (limit : 1 + (room + arity) < 2 ^ 31)
    (run : Exec (model p) j s c result) :
    ∀ {owned : List FVarId}, check P reads arity owned c = true →
      Pending owned frame (room + (arity - owned.length)) s →
      ∀ {v t}, result = .returned v t → Built frame room arity t v := by
  induction run with
  | @letStep s t v j next result d eval rest ih =>
    intro ids ok pending out later final
    simp only [check] at ok
    split at ok
    · rename_i f args shape
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨outside, distinct⟩, more⟩ := ok
      have fresh : ∀ y ∈ ids, y.name ≠ d.fvarId.name :=
        fun y mem => of_decide_eq_true (List.all_eq_true.mp distinct y mem)
      rw [shape] at eval
      obtain ⟨vs, _, called⟩ := Source.evalLet_fap_inv eval
      have facts := calls outside called
      split at more
      · rename_i int
        simp only [Bool.and_eq_true, decide_eq_true_eq] at more
        obtain ⟨⟨unread, lt⟩, cont⟩ := more
        obtain ⟨op, _, rfl⟩ := List.mem_map.mp int
        have le : room + (arity - (d.fvarId :: ids).length) + 1 =
            room + (arity - ids.length) := by simp only [List.length_cons]; omega
        rw [← le] at pending
        exact ih cont (pending.arith (by omega) fresh (facts.2 unread)) final
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at more
        have same : t = s := facts.1 more.1
        subst t
        exact ih more.2 (pending.borrow fresh) final
    · rename_i info args shape
      split at ok
      · rename_i id returned
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at ok
        obtain ⟨⟨ref, same, len⟩, names⟩ := ok
        rw [shape] at eval
        obtain ⟨vs, values, alloc⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).mp eval
        rw [argumentLocals_eq names] at values
        cases rest with
        | «return» read =>
          change State.read (State.write t d.fvarId v) _ = some _ at read
          erw [State.read_write, ite_eq_left same] at read
          cases read
          cases final
          rw [len, Nat.sub_self, Nat.add_zero] at pending
          rw [← len]
          exact pending.finish (by omega) ref values alloc
      · contradiction
    · contradiction
  | _ => simp [check]


/-- Closing the module cannot affect a call outside it. A warm read has
no heap action, and outside the stored cells the original primitives run. -/
theorem calls_closed {P : List (Decl .impure)} {reads : List Name}
    {stored : Name → Option Runtime.Value}
    (storedReads : ∀ f, (stored f).isSome = true → f ∈ reads) :
    Calls ((Source.Model.prims.withWarmCells stored).closeCalls P) P reads := by
  intro f args s t v outside call
  have primitive : (Source.Model.prims.withWarmCells stored).call f args s t v := by
    rcases Source.closedCall_cases call with step | ⟨d, member, named, _⟩
    · exact step
    · exact False.elim (outside (List.mem_map.mpr ⟨d, member, named⟩))
  cases found : stored f with
  | none =>
    rw [Primitives.withWarmCells_call_other found] at primitive
    exact ⟨fun notPrim => False.elim (notPrim (Source.Model.Prim.mem_primNames primitive)),
      fun _ => primitive⟩
  | some val =>
    rw [Primitives.withWarmCells_call_stored found] at primitive
    cases primitive
    exact ⟨fun _ => rfl, fun unread => False.elim (unread (storedReads f (by simp [found])))⟩

/-- Changing only the local environment preserves every ownership token. -/
theorem moveLocals (h : LeafCovered frame s)
    (heap : t.heap = s.heap) (frontier : t.next = s.next) :
    LeafCovered frame t := by
  cases s
  cases t
  cases heap
  cases frontier
  exact ⟨Entry.refl h.1.below h.1.covers h.1.live, h.2⟩

/-- The actual source call returns a fresh numeric constructor, with the
caller frame covered and sufficient room for the next `room` increments. -/
theorem closedCall {P : List (Decl .impure)} {reads : List Name}
    {stored : Name → Option Runtime.Value} (storedReads : ∀ f, (stored f).isSome = true → f ∈ reads)
    {d : Decl .impure} (mem : d ∈ P) (unique : (P.map (·.name)).Nodup)
    (notExtern : d.name ∉ Source.primNames) (unread : d.name ∉ reads)
    {body : Code .impure} (bodyEq : d.value = .code body) {arity : Nat}
    (checked : check P reads arity [] body = true)
    {args : List Runtime.Value}
    (call : ((Source.Model.prims.withWarmCells stored).closeCalls P).call d.name args s t v)
    (leaf : LeafCovered frame s)
    (fits : CountsFit (room + arity) s) (limit : 1 + (room + arity) < 2 ^ 31) :
    Built frame room arity t v := by
  let p := (Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P)
  let R := Source.closedCall (rt := model p) P p.call Source.Model.enter Source.Model.leave
  change R d.name args s t v at call
  rcases Source.closedCall_cases call with
    extern | ⟨member, found, named, actual, val, entry, out, binding, run, rfl⟩
  · have absent : stored d.name = none := by
      cases heq : stored d.name with
      | none => rfl
      | some _ => exact absurd (storedReads _ (by simp [heq])) unread
    change (Source.Model.prims.withWarmCells stored).call d.name args s t v at extern
    rw [Primitives.withWarmCells_call_other absent] at extern
    exact absurd (Source.Model.Prim.mem_primNames extern) notExtern
  obtain rfl := Source.eq_of_mem_of_name_eq unique found mem named
  cases val.symm.trans bodyEq
  obtain ⟨heap, frontier⟩ := State.heap_next_of_bindParams binding
  have start : Pending [] frame (room + arity) entry :=
    ⟨moveLocals leaf heap frontier, fits.of_heap_eq heap, by simp [State.DropsBig], by simp⟩
  have built := sound (calls_closed storedReads) limit run checked start rfl
  exact ⟨built.numeric, moveLocals built.leaf rfl rfl, built.fits⟩

variable {arity : Nat} {drops : List FVarId}

/-- Binding a returned object makes its ownership token available as a
local. All suffix locals retain their numeric facts at distinct names. -/
theorem Built.write (h : Built frame room arity s v)
    (big : s.DropsBig drops) (fresh : ∀ y ∈ drops, y.name ≠ x.name) :
    Retaining x arity 0 drops (s.write x v) ∧ CountsFit room (s.write x v) := by
  have read : (s.write x v).read x = some v := by rw [State.read_write, ite_eq_left rfl]
  refine ⟨Retaining.ofCovered (kept := []) (frame := frame) h.numeric read ?_
    (big.write (fun _ mem same => False.elim (fresh _ mem same))), h.fits⟩
  rw [List.filterMap_cons_some read]
  exact ⟨h.leaf.1.write _ _, h.leaf.2.1.write _ _, h.leaf.2.2⟩

/-- A caller may release a numeric temporary before the first projection.
Swap its token past the newly allocated parent's token, then apply the
ordinary temporary release rule. The count room survives the decrement. -/
theorem Built.afterTemporary {temp : Runtime.Value} {y : FVarId} {check : Bool}
    (h : Built (temp :: frame) room arity s v)
    (big : s.DropsBig (y :: drops)) (fresh : ∀ z ∈ y :: drops, z.name ≠ x.name)
    (readTemp : s.read y = some temp)
    (dec : ReferenceDecrement temp 1 check false none (s.write x v) t) :
    Retaining x arity 0 drops t ∧ CountsFit room t := by
  have read : (s.write x v).read x = some v := by rw [State.read_write, ite_eq_left rfl]
  have kept : (s.write x v).read y = some temp := by
    rw [State.read_write_of_name_ne _ _ _ _ (fresh _ List.mem_cons_self), readTemp]
  refine ⟨Retaining.afterNumeric (s := s.write x v) (kept := []) (frame := frame) h.numeric read ?_
    (big.write (fun _ mem same => False.elim (fresh _ mem same))) kept dec,
    (h.fits.write _ _).decrement dec⟩
  rw [List.filterMap_cons_some kept, List.filterMap_cons_some read]
  exact ⟨(h.leaf.1.perm (List.Perm.swap _ _ _)).write _ _, h.leaf.2.1.write _ _, h.leaf.2.2⟩

end IntBuilder

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

/-- A source count bound can provide the headroom for a checked segment
at a call site which supplies only the ordinary count words. This applies
to `BodyModule.retainedFieldsOnDropsWithBase` and arbitrary source invariants. -/
theorem LocatedRecursiveWith.withCountsOfFit
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {context : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation : ExecResult (Runtime.model primitives) →
      ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure} {returnType : Expr} {room : Nat}
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    {fact : Runtime.State → Prop}
    (recursive : LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some fact) program runtime primitives projectionIds context lowered
      functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation code [] none [WithCounts room good]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some fun s => fact s ∧ CountsFit room s) program runtime primitives projectionIds
      context lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation code [] none [WithCounts 0 good] := by
  intro valid avoids below unreserved _ _ _ _ _ located both typed held
  exact recursive valid avoids below unreserved located
    ⟨both.1.of_zero held.2, both.2⟩ typed held.1

end CertiLean.CompCert.V318.Concrete.Runtime
