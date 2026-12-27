/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.DecrementRefinement
public import CertiLean.Source.Ownership.ReuseRun

/-!
# Runs of the `isShared` switch in every refining model

The runs of the `isShared` switch `let c := isShared x; cases c` that
`Source.Ownership.resetSwitchOf?` reads off the continuation of a `resetjp` join point, in the
model `Runtime.model primitives` of every primitive set whose decrements are `ReferenceDecrement`
steps (`DecrementRefinement primitives`), with a fact of the caller's choice carried along each
step of the arms.

* `Exec.releasedFieldsWith`: the fast arm `(let u := oproj[i] x; dec u)*; jmp j x c` reaches the
  jump at the fact of no remaining field, when each field read and its decrement keep the fact.
* `Exec.maskedFieldsWith`: the slow arm `(inc z)*; dec x; jmp j ◾ c` reaches the jump at the fact
  `done`, when each increment keeps the fact and the decrement of `x` gives `done`.
* `Exec.resetSwitchWith`: the whole switch, with the arm selected by the count of the cell of
  `x`: the run continues with the body of the join point from the binding of its parameters to
  the values of `x` and `c` (fast arm) or to `◾` and the value of `c` (slow arm).

Every primitive set after `Primitives.withConcreteReferenceEffects` refines its decrements
(`withConcreteReferenceEffects_refines`), so these runs cover the counted model as well.
-/

@[expose] public section

namespace CertiLean

open Lean Lean.Compiler.LCNF Source.Ownership CertiLean.Runtime

/-- A run of the fast arm `(let u := oproj[i] x; dec u)*; jmp j x c` of the `isShared` switch
(`releasedFields`) in a model whose decrements refine `ReferenceDecrement`, from a state of
`fact pairs`, when each field read of a pair `(u, i)` and the decrement of the read field go from
`fact ((u, i) :: rest)` to `fact rest`: the run reaches the jump at a state of `fact []`, in which
`x` and `c` read `token` and `flag`, and continues with the body of `j` with its parameters bound
to `token` and `flag`. -/
theorem Exec.releasedFieldsWith {primitives : Primitives}
    (refinement : DecrementRefinement primitives) {joins : JoinEnv} {j x c : FVarId}
    {fact : List (FVarId × Nat) → Runtime.State → Prop}
    (step :
      ∀ {pair : FVarId × Nat} {pairs : List (FVarId × Nat)} {state later : Runtime.State}
        {object field : Value},
        fact (pair :: pairs) state → state.read x = some object →
          ObjectProjection pair.2 object state state field →
          ReferenceDecrement field 1 true false none (state.write pair.1 field) later →
          fact pairs later) :
    ∀ {fuel : Nat} {code : Code .impure} {pairs : List (FVarId × Nat)} {state : Runtime.State}
      {result : ExecResult (Runtime.model primitives)},
      releasedFields j x c fuel code = some pairs →
      Exec (Runtime.model primitives) joins state code result → fact pairs state →
      ∃ (atJump : Runtime.State) (token flag : Value) (decl : FunDecl .impure)
        (atEntry : Runtime.State),
        fact [] atJump ∧ atJump.read x = some token ∧ atJump.read c = some flag ∧
        joins j = some decl ∧
        bindParams (Runtime.model primitives) decl.params.toList [token, flag] atJump =
          some atEntry ∧
        Exec (Runtime.model primitives) joins atEntry decl.value result
  | 0, _, _, _, _, hparse, _, _ => by simp [releasedFields] at hparse
  | fuel + 1, _, _, state, _, hparse, hexec, holds => by
    rcases releasedFields_succ_eq_some hparse with
      ⟨decl, i, next, pairs', rfl, hvalue, hrest, rfl⟩ | ⟨args, rfl, hargs, rfl⟩
    · obtain ⟨evaluated, _, heval, hnext⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
      rw [hvalue] at heval
      obtain ⟨object, hobject, hprojection⟩ :=
        (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp heval
      have hprojection : ObjectProjection i object state evaluated _ := hprojection
      have hsame := hprojection.preservesState
      rw [hsame] at hprojection hnext
      obtain ⟨_, later, hread, hdec, hnext'⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp hnext
      change (state.write decl.fvarId _).read decl.fvarId = some _ at hread
      simp only [State.read, State.write, ↓reduceIte] at hread
      obtain rfl := Option.some.inj hread
      exact Exec.releasedFieldsWith refinement step hrest hnext'
        (step (pair := (decl.fvarId, i)) holds hobject hprojection (refinement.decrement hdec))
    · obtain ⟨decl, _, atEntry, hjoin, hevals, hbind, hbody⟩ :=
        (Exec.jump_iff _ _ _ _ _ _).mp hexec
      rw [hargs] at hevals
      cases hevals with
      | cons hfirst hevals =>
        cases hevals with
        | cons hsecond hnil =>
          cases hnil
          cases hfirst with
          | fvar hfirst =>
            cases hsecond with
            | fvar hsecond =>
              exact ⟨state, _, _, decl, atEntry, holds, hfirst, hsecond, hjoin, hbind, hbody⟩

/-- A run of the slow arm `(inc z)*; dec x; jmp j ◾ c` of the `isShared` switch (`maskedFields`)
in a model whose decrements refine `ReferenceDecrement`, from a state of `fact zs`, when each
increment of a `z` goes from `fact (z :: rest)` to `fact rest` and the decrement of the value of
`x` from `fact []` to `done`: the run reaches the jump at a state of `done`, in which `c` reads
`flag`, and continues with the body of `j` with its parameters bound to `◾` and `flag`. -/
theorem Exec.maskedFieldsWith {primitives : Primitives}
    (refinement : DecrementRefinement primitives) {joins : JoinEnv} {j x c : FVarId}
    {fact : List FVarId → Runtime.State → Prop} {done : Runtime.State → Prop}
    (step :
      ∀ {z : FVarId} {zs : List FVarId} {state later : Runtime.State} {value : Value},
        fact (z :: zs) state → state.read z = some value →
          Increment value 1 true false state later → fact zs later)
    (last :
      ∀ {state later : Runtime.State} {value : Value},
        fact [] state → state.read x = some value →
          ReferenceDecrement value 1 true false none state later → done later) :
    ∀ {fuel : Nat} {code : Code .impure} {zs : List FVarId} {state : Runtime.State}
      {result : ExecResult (Runtime.model primitives)},
      maskedFields j x c fuel code = some zs →
      Exec (Runtime.model primitives) joins state code result → fact zs state →
      ∃ (atJump : Runtime.State) (flag : Value) (decl : FunDecl .impure)
        (atEntry : Runtime.State),
        done atJump ∧ atJump.read c = some flag ∧ joins j = some decl ∧
        bindParams (Runtime.model primitives) decl.params.toList [.erased, flag] atJump =
          some atEntry ∧
        Exec (Runtime.model primitives) joins atEntry decl.value result
  | 0, _, _, _, _, hparse, _, _ => by simp [maskedFields] at hparse
  | fuel + 1, _, _, state, _, hparse, hexec, holds => by
    rcases maskedFields_succ_eq_some hparse with
      ⟨z, next, zs', rfl, hrest, rfl⟩ | ⟨args, rfl, hargs, rfl⟩
    · obtain ⟨_, _, hread, hincrement, hnext⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp hexec
      exact Exec.maskedFieldsWith refinement step last hrest hnext (step holds hread hincrement)
    · obtain ⟨_, final, hread, hdecrement, hnext⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp hexec
      obtain ⟨decl, _, atEntry, hjoin, hevals, hbind, hbody⟩ :=
        (Exec.jump_iff _ _ _ _ _ _).mp hnext
      rw [hargs] at hevals
      cases hevals with
      | cons hfirst hevals =>
        cases hevals with
        | cons hsecond hnil =>
          cases hnil
          cases hfirst
          cases hsecond with
          | fvar hsecond =>
            exact ⟨final, _, decl, atEntry, last holds hread (refinement.decrement hdecrement),
              hsecond, hjoin, hbind, hbody⟩

/-- A run of the `isShared` switch that `resetSwitchOf?` reads off the continuation of the join
point `decl`, with `decl` among the join points, in a model whose decrements refine
`ReferenceDecrement`, from a state in which `x` holds the token `.heap cell` of the object
`object`. For an exclusive `object` the fast arm runs from `fast sw.released` at the state with
`c` holding `0` (`fastStart`) with the steps `fastStep` of `Exec.releasedFieldsWith`; for a shared
one the slow arm runs from `slow sw.masked` at the state with `c` holding `1` (`slowStart`) with
the steps of `Exec.maskedFieldsWith`. The run continues with the body of `decl` from the binding
of its parameters at the jump: to the values `token` and `flag` of `x` and `c` at a state of
`fast []`, or to `◾` and the value `flag` of `c` at a state of `slowDone`. -/
theorem Exec.resetSwitchWith {primitives : Primitives}
    (refinement : DecrementRefinement primitives) {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch} {state : Runtime.State}
    {result : ExecResult (Runtime.model primitives)} {cell : Address} {object : HeapObject}
    {fast : List (FVarId × Nat) → Runtime.State → Prop} {slow : List FVarId → Runtime.State → Prop}
    {slowDone : Runtime.State → Prop}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hexec : Exec (Runtime.model primitives) (joins.insert decl) state next result)
    (hx : state.read sw.origin = some (.heap cell)) (hlookup : state.heap cell = some object)
    (fastStart : object.header.references.isExclusive = true →
      fast sw.released (state.write sw.check (.scalar (.uint8 0))))
    (fastStep :
      ∀ {pair : FVarId × Nat} {pairs : List (FVarId × Nat)} {state later : Runtime.State}
        {object field : Value},
        fast (pair :: pairs) state → state.read sw.origin = some object →
          ObjectProjection pair.2 object state state field →
          ReferenceDecrement field 1 true false none (state.write pair.1 field) later →
          fast pairs later)
    (slowStart : object.header.references.isExclusive = false →
      slow sw.masked (state.write sw.check (.scalar (.uint8 1))))
    (slowStep :
      ∀ {z : FVarId} {zs : List FVarId} {state later : Runtime.State} {value : Value},
        slow (z :: zs) state → state.read z = some value →
          Increment value 1 true false state later → slow zs later)
    (slowLast :
      ∀ {state later : Runtime.State} {value : Value},
        slow [] state → state.read sw.origin = some value →
          ReferenceDecrement value 1 true false none state later → slowDone later) :
    ∃ atJump atEntry : Runtime.State,
      ((object.header.references.isExclusive = true ∧ ∃ token flag : Value,
          fast [] atJump ∧ atJump.read sw.origin = some token ∧
          atJump.read sw.check = some flag ∧
          bindParams (Runtime.model primitives) decl.params.toList [token, flag] atJump =
            some atEntry) ∨
        (object.header.references.isExclusive = false ∧ ∃ flag : Value,
          slowDone atJump ∧ atJump.read sw.check = some flag ∧
          bindParams (Runtime.model primitives) decl.params.toList [.erased, flag] atJump =
            some atEntry)) ∧
      Exec (Runtime.model primitives) (joins.insert decl) atEntry decl.value result := by
  obtain ⟨_, _, letDecl, cases, fastCode, slowCode, -, rfl, hcheck, hvalue, hdiscr, -, hfast,
    hslow, hreleased, hmasked, -, -⟩ := resetSwitchOf?_eq_some hswitch
  obtain ⟨evaluated, _, heval, hnext⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
  rw [hvalue] at heval
  obtain ⟨_, hread, hshared⟩ := (EvalLet.isShared_iff _ _ _ _ _ _).mp heval
  obtain rfl := Option.some.inj (hread.symm.trans hx)
  have hshared : IsShared (.heap cell) state evaluated _ := hshared
  have hsame := hshared.preservesState
  rw [hsame] at hshared hnext
  cases hshared with
  | heap hlookup' =>
    obtain rfl := Option.some.inj (hlookup.symm.trans hlookup')
    obtain ⟨_, _, _, hdiscrRead, htag, hselect, hbody⟩ := (Exec.cases_iff _ _ _ _ _).mp hnext
    rw [hdiscr, hcheck] at hdiscrRead
    rw [hcheck] at hbody
    change (state.write sw.check _).read sw.check = some _ at hdiscrRead
    simp only [State.read, State.write, ↓reduceIte] at hdiscrRead
    obtain rfl := Option.some.inj hdiscrRead
    obtain rfl := Option.some.inj ((Runtime.Value.readTag?_uint8 _ _ _).symm.trans htag)
    have hjoin : (joins.insert decl) decl.fvarId = some decl := by simp [JoinEnv.insert]
    cases hexclusive : object.header.references.isExclusive
    · have hflag : object.header.references.sharedFlag = 1 := by
        simp [RefCount.sharedFlag, hexclusive]
      rw [hflag] at hselect hbody
      obtain rfl := Option.some.inj (hselect.symm.trans hslow)
      obtain ⟨atJump, flag, decl', atEntry, hdone, hc, hjoin', hbind, hrun⟩ :=
        Exec.maskedFieldsWith refinement slowStep slowLast hmasked hbody (slowStart hexclusive)
      obtain rfl := Option.some.inj (hjoin'.symm.trans hjoin)
      exact ⟨atJump, atEntry, Or.inr ⟨rfl, flag, hdone, hc, hbind⟩, hrun⟩
    · have hflag : object.header.references.sharedFlag = 0 := by
        simp [RefCount.sharedFlag, hexclusive]
      rw [hflag] at hselect hbody
      obtain rfl := Option.some.inj (hselect.symm.trans hfast)
      obtain ⟨atJump, token, flag, decl', atEntry, hdone, htoken, hc, hjoin', hbind, hrun⟩ :=
        Exec.releasedFieldsWith refinement fastStep hreleased hbody (fastStart hexclusive)
      obtain rfl := Option.some.inj (hjoin'.symm.trans hjoin)
      exact ⟨atJump, atEntry, Or.inl ⟨rfl, token, flag, hdone, htoken, hc, hbind⟩, hrun⟩

end CertiLean
