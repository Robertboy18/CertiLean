/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Closed
public import CertiLean.Runtime.RefCount.LastReference

import all Lean.Compiler.LCNF.Basic

/-!
# Runs keep uncounted objects

A run of impure code keeps every relation between states that each of its steps keeps
(`Exec.keeps`): writes of locals, `let` evaluations, field and tag updates, increments, decrements
and deletions, at an invariant of the states that the steps preserve, or the same steps but
deletions when the code has no `del` (`DelFree`, also in the bodies of its join points), or the
same steps but object field writes when it has no `oset` (`SetFree`, `Exec.keepsSetFree`); and it is
a run under every call relation that contains the calls from the states where the invariant holds
and that are related to its first state (`EvalLet.withCallFrom` for one `let`). On the counted runtime model, below the heap frontier
(`State.HeapBelowNext`), the steps that the model defines keep every uncounted object uncounted
(`State.KeepsUncounted`), so a `DelFree` run whose primitives keep them
(`Primitives.KeepsUncounted`) does too, and it is a run under the calls from the states below
their heap frontier that keep the uncounted objects of its first state (`Exec.keepsUncounted`);
every persistent value of its first state is persistent in its last one (`Exec.persistent`). A
`del` frees its object whatever its count, so `del` is left out.
-/

@[expose] public section

namespace CertiLean

open Lean Lean.Compiler.LCNF

/-- The state an execution ends in: the state of its returned value or of its unreachable
code. -/
def ExecResult.state {rt : RuntimeModel} : ExecResult rt → rt.State
  | .returned _ state => state
  | .unreachable state => state

/-- The binding of parameters keeps a reflexive and transitive relation `keeps` and an
invariant `holds` that every write keeps. -/
theorem bindParams_keeps {rt : RuntimeModel} {holds : rt.State → Prop}
    {keeps : rt.State → rt.State → Prop} (refl : ∀ state, keeps state state)
    (trans : ∀ {first second third}, keeps first second → keeps second third →
      keeps first third)
    (write : ∀ {state} (fvarId : FVarId) (value : rt.Value), holds state →
      holds (rt.write state fvarId value) ∧ keeps state (rt.write state fvarId value)) :
    ∀ {params : List (Param .impure)} {values : List rt.Value} {state state' : rt.State},
      bindParams rt params values state = some state' → holds state →
        holds state' ∧ keeps state state'
  | [], [], state, state', bound, start => by
      simp only [bindParams, Option.some.injEq] at bound
      subst bound
      exact ⟨start, refl state⟩
  | [], _ :: _, _, _, bound, _ => by simp [bindParams] at bound
  | _ :: _, [], _, _, bound, _ => by simp [bindParams] at bound
  | param :: _, value :: _, _, _, bound, start => by
      simp only [bindParams] at bound
      have written := write param.fvarId value start
      have rest :=
        bindParams_keeps (holds := holds) (keeps := keeps) refl trans write bound written.1
      exact ⟨rest.1, trans written.2 rest.2⟩

/-- An evaluation of a `let` value from `state` is an evaluation under every call relation
`calls` that contains the calls of `rt` from `state`: its one call, of a full application, is
from its first state. -/
theorem EvalLet.withCallFrom {rt : RuntimeModel} {calls : Source.CallRel rt}
    {state state' : rt.State} {type : Expr} {value : LetValue .impure} {result : rt.Value}
    (called : ∀ name values after result, rt.call name values state after result →
      calls name values state after result)
    (evaluated : EvalLet rt state type value state' result) :
    EvalLet (Source.withCall rt calls) state type value state' result := by
  cases evaluated <;> constructor <;>
    first | assumption | exact Source.evalArgs_withCall ‹_› | exact called _ _ _ _ ‹_›

/-- `DelFree code`: no `del` occurs in `code`, in the bodies of its join points or in its
alternatives. -/
inductive DelFree : Code .impure → Prop
  | «let» {decl : LetDecl .impure} {next : Code .impure} :
      DelFree next → DelFree (.let decl next)
  | jp {decl : FunDecl .impure} {next : Code .impure} :
      DelFree decl.value → DelFree next → DelFree (.jp decl next)
  | jmp {fvarId : FVarId} {args : Array (Arg .impure)} : DelFree (.jmp fvarId args)
  | «cases» {cases : Cases .impure} :
      (∀ alt ∈ cases.alts.toList, DelFree alt.getCode) → DelFree (.cases cases)
  | «return» {fvarId : FVarId} : DelFree (.return fvarId)
  | unreach {type : Expr} : DelFree (.unreach type)
  | oset {fvarId : FVarId} {index : Nat} {arg : Arg .impure} {next : Code .impure} :
      DelFree next → DelFree (.oset fvarId index arg next)
  | uset {fvarId : FVarId} {index : Nat} {valueId : FVarId} {next : Code .impure} :
      DelFree next → DelFree (.uset fvarId index valueId next)
  | sset {fvarId : FVarId} {index offset : Nat} {valueId : FVarId} {type : Expr}
      {next : Code .impure} :
      DelFree next → DelFree (.sset fvarId index offset valueId type next)
  | setTag {fvarId : FVarId} {tag : Nat} {next : Code .impure} :
      DelFree next → DelFree (.setTag fvarId tag next)
  | inc {fvarId : FVarId} {count : Nat} {check persistent : Bool} {next : Code .impure} :
      DelFree next → DelFree (.inc fvarId count check persistent next)
  | dec {fvarId : FVarId} {count : Nat} {check persistent : Bool} {objects : Option Nat}
      {next : Code .impure} :
      DelFree next → DelFree (.dec fvarId count check persistent objects next)

/-- `joins.DelFree`: the body of every join point of `joins` is `DelFree`. -/
def JoinEnv.DelFree (joins : JoinEnv) : Prop :=
  ∀ fvarId decl, joins fvarId = some decl → CertiLean.DelFree decl.value

/-- The empty join environment is `DelFree`. -/
theorem JoinEnv.empty_delFree : JoinEnv.empty.DelFree := fun _ _ lookup => by
  simp [JoinEnv.empty] at lookup

/-- A join point with a `DelFree` body keeps a join environment `DelFree`. -/
theorem JoinEnv.DelFree.insert {joins : JoinEnv} {decl : FunDecl .impure}
    (free : joins.DelFree) (body : CertiLean.DelFree decl.value) :
    (joins.insert decl).DelFree := by
  intro fvarId found lookup
  unfold JoinEnv.insert at lookup
  split at lookup
  · cases lookup
    exact body
  · exact free _ _ lookup

/-- `SetFree code`: no `oset` (a write of an object field) occurs in `code`, in the bodies of
its join points or in its alternatives. -/
inductive SetFree : Code .impure → Prop
  | «let» {decl : LetDecl .impure} {next : Code .impure} :
      SetFree next → SetFree (.let decl next)
  | jp {decl : FunDecl .impure} {next : Code .impure} :
      SetFree decl.value → SetFree next → SetFree (.jp decl next)
  | jmp {fvarId : FVarId} {args : Array (Arg .impure)} : SetFree (.jmp fvarId args)
  | «cases» {cases : Cases .impure} :
      (∀ alt ∈ cases.alts.toList, SetFree alt.getCode) → SetFree (.cases cases)
  | «return» {fvarId : FVarId} : SetFree (.return fvarId)
  | unreach {type : Expr} : SetFree (.unreach type)
  | uset {fvarId : FVarId} {index : Nat} {valueId : FVarId} {next : Code .impure} :
      SetFree next → SetFree (.uset fvarId index valueId next)
  | sset {fvarId : FVarId} {index offset : Nat} {valueId : FVarId} {type : Expr}
      {next : Code .impure} :
      SetFree next → SetFree (.sset fvarId index offset valueId type next)
  | setTag {fvarId : FVarId} {tag : Nat} {next : Code .impure} :
      SetFree next → SetFree (.setTag fvarId tag next)
  | inc {fvarId : FVarId} {count : Nat} {check persistent : Bool} {next : Code .impure} :
      SetFree next → SetFree (.inc fvarId count check persistent next)
  | dec {fvarId : FVarId} {count : Nat} {check persistent : Bool} {objects : Option Nat}
      {next : Code .impure} :
      SetFree next → SetFree (.dec fvarId count check persistent objects next)
  | del {fvarId : FVarId} {next : Code .impure} : SetFree next → SetFree (.del fvarId next)

/-- `joins.SetFree`: the body of every join point of `joins` is `SetFree`. -/
def JoinEnv.SetFree (joins : JoinEnv) : Prop :=
  ∀ fvarId decl, joins fvarId = some decl → CertiLean.SetFree decl.value

/-- The empty join environment is `SetFree`. -/
theorem JoinEnv.empty_setFree : JoinEnv.empty.SetFree := fun _ _ lookup => by
  simp [JoinEnv.empty] at lookup

/-- A join point with a `SetFree` body keeps a join environment `SetFree`. -/
theorem JoinEnv.SetFree.insert {joins : JoinEnv} {decl : FunDecl .impure}
    (free : joins.SetFree) (body : CertiLean.SetFree decl.value) :
    (joins.insert decl).SetFree := by
  intro fvarId found lookup
  unfold JoinEnv.insert at lookup
  split at lookup
  · cases lookup
    exact body
  · exact free _ _ lookup

/-- **A run keeps every relation that its steps keep, also when the code writes no object field.**
For a reflexive and transitive relation `keeps` between states and an invariant `holds`, when every
write of a local, `let` evaluation, `usize` and scalar field update, tag update, increment and
decrement from a state where `holds` holds keeps `holds` and is related by `keeps`, either every
object field write does too or the code and the bodies of the join environment are `SetFree`, and
either every deletion does too or they are `DelFree`, every run from such a state ends in a state
where `holds` holds, related to the first one by `keeps`, and is a run under every call relation
`calls` that contains the calls of `rt` from the states where `holds` holds that the first state
is related to by `keeps` (every step of the run starts in such a state; `EvalLet.withCallFrom`).
Join points enter their bodies after the binding of their parameters (`bindParams_keeps`), and
case splits enter the selected alternative at the same state. At the first disjuncts it covers
every run of every runtime model (`Exec.keeps`); at the second ones the runs without `oset` or
without `del`, for a relation that the model's field writes or deletions need not keep. -/
theorem Exec.keepsSetFree {rt : RuntimeModel} (holds : rt.State → Prop)
    (keeps : rt.State → rt.State → Prop) (refl : ∀ state, keeps state state)
    (trans : ∀ {first second third}, keeps first second → keeps second third →
      keeps first third)
    (write : ∀ {state} (fvarId : FVarId) (value : rt.Value), holds state →
      holds (rt.write state fvarId value) ∧ keeps state (rt.write state fvarId value))
    (evalLet : ∀ {state type value state' result}, EvalLet rt state type value state' result →
      holds state → holds state' ∧ keeps state state')
    (usizeSet : ∀ {object index value state state'},
      rt.usizeSet object index value state state' → holds state → holds state' ∧ keeps state state')
    (scalarSet : ∀ {object index offset value type state state'},
      rt.scalarSet object index offset value type state state' → holds state →
        holds state' ∧ keeps state state')
    (setTag : ∀ {object tag state state'},
      rt.setTag object tag state state' → holds state → holds state' ∧ keeps state state')
    (increment : ∀ {value count check persistent state state'},
      rt.increment value count check persistent state state' → holds state →
        holds state' ∧ keeps state state')
    (decrement : ∀ {value count check persistent objects state state'},
      rt.decrement value count check persistent objects state state' → holds state →
        holds state' ∧ keeps state state')
    {joins : JoinEnv} {state : rt.State} {code : Code .impure} {result : ExecResult rt}
    (execution : Exec rt joins state code result) :
    (∀ {object index value state state'}, rt.objectSet object index value state state' →
        holds state → holds state' ∧ keeps state state') ∨ SetFree code ∧ joins.SetFree →
    (∀ {value before after}, rt.delete value before after → holds before →
        holds after ∧ keeps before after) ∨ DelFree code ∧ joins.DelFree →
      holds state → (holds result.state ∧ keeps state result.state) ∧
        ∀ calls : Source.CallRel rt,
          (∀ name values later after value, holds later → keeps state later →
            rt.call name values later after value → calls name values later after value) →
          Exec (Source.withCall rt calls) joins state code
            (Source.ExecResult.withCall rt calls result) := by
  have chain : ∀ {first second : rt.State} {last : ExecResult rt}
      {rest whole : Source.CallRel rt → Prop},
      (holds first → holds second ∧ keeps first second) →
      (holds second → (holds last.state ∧ keeps second last.state) ∧
        ∀ calls : Source.CallRel rt,
          (∀ name values later after value, holds later → keeps second later →
            rt.call name values later after value → calls name values later after value) →
          rest calls) →
      (∀ calls : Source.CallRel rt, holds first →
        (∀ name values later after value, holds later → keeps first later →
          rt.call name values later after value → calls name values later after value) →
        rest calls → whole calls) →
      holds first → (holds last.state ∧ keeps first last.state) ∧
        ∀ calls : Source.CallRel rt,
          (∀ name values later after value, holds later → keeps first later →
            rt.call name values later after value → calls name values later after value) →
          whole calls :=
    fun step rest build start =>
      have first := step start
      have last := rest first.1
      ⟨⟨last.1.1, trans first.2 last.1.2⟩, fun calls called =>
        build calls start called (last.2 calls fun _ _ _ _ _ holds related call =>
          called _ _ _ _ _ holds (trans first.2 related) call)⟩
  have same : ∀ {state : rt.State}, holds state → holds state ∧ keeps state state :=
    fun start => ⟨start, refl _⟩
  induction execution with
  | letStep evaluated _ next =>
      exact fun sets deletes => chain
        (fun start =>
          have evaluatedKeeps := evalLet evaluated start
          have written := write _ _ evaluatedKeeps.1
          ⟨written.1, trans evaluatedKeeps.2 written.2⟩)
        (next (sets.imp_right fun ⟨free, joinsFree⟩ => ⟨by cases free; assumption, joinsFree⟩)
          (deletes.imp_right fun ⟨free, joinsFree⟩ => ⟨by cases free; assumption, joinsFree⟩))
        fun _ start called run =>
          .letStep (EvalLet.withCallFrom
            (fun _ _ _ _ call => called _ _ _ _ _ start (refl _) call) evaluated) run
  | joinPoint _ next =>
      exact fun sets deletes => chain same
        (next (sets.imp_right fun ⟨free, joinsFree⟩ => by
          cases free with
          | jp body free => exact ⟨free, joinsFree.insert body⟩)
          (deletes.imp_right fun ⟨free, joinsFree⟩ => by
          cases free with
          | jp body free => exact ⟨free, joinsFree.insert body⟩))
        fun _ _ _ run => .joinPoint run
  | jump join arguments bound _ body =>
      exact fun sets deletes =>
        chain (bindParams_keeps refl trans write bound)
          (body (sets.imp_right fun ⟨_, joinsFree⟩ => ⟨joinsFree _ _ join, joinsFree⟩)
            (deletes.imp_right fun ⟨_, joinsFree⟩ => ⟨joinsFree _ _ join, joinsFree⟩))
          fun _ _ _ run =>
            .jump join (Source.evalArgs_withCall arguments)
              ((Source.bindParams_withCall _ _ _ _).trans bound) run
  | «cases» discr tag select _ body =>
      exact fun sets deletes => chain same
        (body (sets.imp_right fun ⟨free, joinsFree⟩ => by
          cases free with
          | «cases» alternatives =>
              exact ⟨selectAlt?_of_forall (Q := fun alt => SetFree alt.getCode)
                (fun _ _ free => free) (fun _ free => free) alternatives select, joinsFree⟩)
          (deletes.imp_right fun ⟨free, joinsFree⟩ => by
          cases free with
          | «cases» alternatives =>
              exact ⟨selectAlt?_of_forall (Q := fun alt => DelFree alt.getCode)
                (fun _ _ free => free) (fun _ free => free) alternatives select, joinsFree⟩))
        fun _ _ _ run => .cases discr tag select run
  | «return» read => exact fun _ _ start => ⟨same start, fun _ _ => .return read⟩
  | unreachable => exact fun _ _ start => ⟨same start, fun _ _ => .unreachable⟩
  | objectSet object value set _ next =>
      intro sets deletes
      rcases sets with objectSet | ⟨free, _⟩
      · exact chain (objectSet set)
          (next (.inl objectSet)
            (deletes.imp_right fun ⟨free, joinsFree⟩ => ⟨by cases free; assumption, joinsFree⟩))
          fun _ _ _ run => .objectSet object (Source.evalArg_withCall value) set run
      · nomatch free
  | usizeSet object value set _ next =>
      exact fun sets deletes =>
        chain (usizeSet set)
          (next (sets.imp_right fun ⟨free, joinsFree⟩ => ⟨by cases free; assumption, joinsFree⟩)
          (deletes.imp_right fun ⟨free, joinsFree⟩ => ⟨by cases free; assumption, joinsFree⟩))
          fun _ _ _ run => .usizeSet object value set run
  | scalarSet object value set _ next =>
      exact fun sets deletes =>
        chain (scalarSet set)
          (next (sets.imp_right fun ⟨free, joinsFree⟩ => ⟨by cases free; assumption, joinsFree⟩)
          (deletes.imp_right fun ⟨free, joinsFree⟩ => ⟨by cases free; assumption, joinsFree⟩))
          fun _ _ _ run => .scalarSet object value set run
  | setTag object set _ next =>
      exact fun sets deletes =>
        chain (setTag set)
          (next (sets.imp_right fun ⟨free, joinsFree⟩ => ⟨by cases free; assumption, joinsFree⟩)
          (deletes.imp_right fun ⟨free, joinsFree⟩ => ⟨by cases free; assumption, joinsFree⟩))
          fun _ _ _ run => .setTag object set run
  | increment read step _ next =>
      exact fun sets deletes =>
        chain (increment step)
          (next (sets.imp_right fun ⟨free, joinsFree⟩ => ⟨by cases free; assumption, joinsFree⟩)
          (deletes.imp_right fun ⟨free, joinsFree⟩ => ⟨by cases free; assumption, joinsFree⟩))
          fun _ _ _ run => .increment read step run
  | decrement read step _ next =>
      exact fun sets deletes =>
        chain (decrement step)
          (next (sets.imp_right fun ⟨free, joinsFree⟩ => ⟨by cases free; assumption, joinsFree⟩)
          (deletes.imp_right fun ⟨free, joinsFree⟩ => ⟨by cases free; assumption, joinsFree⟩))
          fun _ _ _ run => .decrement read step run
  | delete read step _ next =>
      intro sets deletes
      rcases deletes with delete | ⟨free, _⟩
      · exact chain (delete step)
          (next (sets.imp_right fun ⟨free, joinsFree⟩ => ⟨by cases free; assumption, joinsFree⟩)
            (.inl delete))
          fun _ _ _ run => .delete read step run
      · nomatch free

/-- **A run keeps every relation that its steps keep.** For a reflexive and transitive relation
`keeps` between states and an invariant `holds`, when every write of a local, `let` evaluation,
object, `usize` and scalar field update, tag update, increment and decrement from a state where
`holds` holds keeps `holds` and is related by `keeps`, and either every deletion does too or the
code and the bodies of the join environment are `DelFree`, every run from such a state ends in a
state where `holds` holds, related to the first one by `keeps`, and is a run under every call
relation `calls` that contains the calls of `rt` from the states where `holds` holds that the
first state is related to by `keeps` (every step of the run starts in such a state;
`EvalLet.withCallFrom`). Join points enter their bodies after the binding of their parameters
(`bindParams_keeps`), and case splits enter the selected alternative at the same state. At the
first disjunct it covers every run of every runtime model (a deletion is one more step); at the
second the runs without `del`, for a model whose deletions need not keep `holds`
(`Exec.keepsSetFree` at a model whose field writes keep them). -/
theorem Exec.keeps {rt : RuntimeModel} (holds : rt.State → Prop)
    (keeps : rt.State → rt.State → Prop) (refl : ∀ state, keeps state state)
    (trans : ∀ {first second third}, keeps first second → keeps second third →
      keeps first third)
    (write : ∀ {state} (fvarId : FVarId) (value : rt.Value), holds state →
      holds (rt.write state fvarId value) ∧ keeps state (rt.write state fvarId value))
    (evalLet : ∀ {state type value state' result}, EvalLet rt state type value state' result →
      holds state → holds state' ∧ keeps state state')
    (objectSet : ∀ {object index value state state'},
      rt.objectSet object index value state state' → holds state →
        holds state' ∧ keeps state state')
    (usizeSet : ∀ {object index value state state'},
      rt.usizeSet object index value state state' → holds state → holds state' ∧ keeps state state')
    (scalarSet : ∀ {object index offset value type state state'},
      rt.scalarSet object index offset value type state state' → holds state →
        holds state' ∧ keeps state state')
    (setTag : ∀ {object tag state state'},
      rt.setTag object tag state state' → holds state → holds state' ∧ keeps state state')
    (increment : ∀ {value count check persistent state state'},
      rt.increment value count check persistent state state' → holds state →
        holds state' ∧ keeps state state')
    (decrement : ∀ {value count check persistent objects state state'},
      rt.decrement value count check persistent objects state state' → holds state →
        holds state' ∧ keeps state state')
    {joins : JoinEnv} {state : rt.State} {code : Code .impure} {result : ExecResult rt}
    (execution : Exec rt joins state code result) :
    (∀ {value before after}, rt.delete value before after → holds before →
        holds after ∧ keeps before after) ∨ DelFree code ∧ joins.DelFree →
      holds state → (holds result.state ∧ keeps state result.state) ∧
        ∀ calls : Source.CallRel rt,
          (∀ name values later after value, holds later → keeps state later →
            rt.call name values later after value → calls name values later after value) →
          Exec (Source.withCall rt calls) joins state code
            (Source.ExecResult.withCall rt calls result) :=
  Exec.keepsSetFree holds keeps refl trans write evalLet usizeSet scalarSet setTag increment
    decrement execution (.inl objectSet)

end CertiLean

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- `state.KeepsUncounted later`: every uncounted object of `state` is at its address in `later`,
uncounted. -/
def State.KeepsUncounted (state later : State) : Prop :=
  ∀ address object, state.heap address = some object →
    object.header.references = .uncounted →
      ∃ object', later.heap address = some object' ∧ object'.header.references = .uncounted

/-- `state.KeepsBelow later`: from a state below its heap frontier, `later` is below its heap
frontier and keeps every uncounted object of `state` uncounted. -/
def State.KeepsBelow (state later : State) : Prop :=
  state.HeapBelowNext → later.HeapBelowNext ∧ state.KeepsUncounted later

/-- Every state keeps its own uncounted objects and frontier. -/
theorem State.keepsBelow_refl (state : State) : state.KeepsBelow state := fun bounded =>
  ⟨bounded, fun _ object lookup uncounted => ⟨object, lookup, uncounted⟩⟩

/-- An allocation keeps every uncounted object uncounted and the heap below its frontier: it
writes only the frontier address. -/
theorem State.allocate_keepsBelow (state : State) (object : HeapObject) :
    state.KeepsBelow (state.allocate object).1 := fun bounded =>
  ⟨state.allocate_heapBelowNext object bounded, fun address found lookup uncounted =>
    ⟨found, by
      rw [state.allocate_preserves_lookup object address (Nat.ne_of_lt (bounded _ _ lookup))]
      exact lookup, uncounted⟩⟩

/-- The replacement of an object of the heap by one with the same count keeps every uncounted
object uncounted and the heap below its frontier. -/
theorem State.replaceObject_keepsBelow {state : State} {address : Address}
    {object replacement : HeapObject} (lookup : state.heap address = some object)
    (references : replacement.header.references = object.header.references) :
    state.KeepsBelow (state.replaceObject address replacement) := fun bounded =>
  ⟨state.replaceObject_heapBelowNext address object replacement bounded lookup,
    fun candidate found candidateLookup uncounted => by
      by_cases same : candidate = address
      · subst same
        obtain rfl := Option.some.inj (lookup.symm.trans candidateLookup)
        exact ⟨replacement, by simp [State.replaceObject], references.trans uncounted⟩
      · exact ⟨found, by simpa [State.replaceObject, Heap.insert, same] using candidateLookup,
          uncounted⟩⟩

/-- `primitives.KeepsUncounted`: every step of the primitives `primitives` other than a deletion,
from a state below its heap frontier, keeps the heap below its frontier and every uncounted object
uncounted (`State.KeepsBelow`). -/
structure Primitives.KeepsUncounted (primitives : Primitives) : Prop where
  /-- Literals keep uncounted objects. -/
  literal : ∀ {literal state state' value}, primitives.literal literal state state' value →
    state.KeepsBelow state'
  /-- Calls keep uncounted objects. -/
  call : ∀ {name arguments state state' result},
    primitives.call name arguments state state' result → state.KeepsBelow state'
  /-- Partial applications keep uncounted objects. -/
  partialApply : ∀ {name arguments state state' result},
    primitives.partialApply name arguments state state' result → state.KeepsBelow state'
  /-- Closure applications keep uncounted objects. -/
  applyClosure : ∀ {closure arguments state state' result},
    primitives.applyClosure closure arguments state state' result → state.KeepsBelow state'
  /-- Resets keep uncounted objects. -/
  reset : ∀ {fields object state state' result},
    primitives.reset fields object state state' result → state.KeepsBelow state'
  /-- Reuses keep uncounted objects. -/
  reuse : ∀ {object info updateHeader arguments state state' result},
    primitives.reuse object info updateHeader arguments state state' result →
      state.KeepsBelow state'
  /-- Boxing keeps uncounted objects. -/
  box : ∀ {type value state state' result}, primitives.box type value state state' result →
    state.KeepsBelow state'
  /-- Unboxing keeps uncounted objects. -/
  unbox : ∀ {type value state state' result}, primitives.unbox type value state state' result →
    state.KeepsBelow state'
  /-- Decrements keep uncounted objects. -/
  decrement : ∀ {value count check persistent objects state state'},
    primitives.decrement value count check persistent objects state state' →
      state.KeepsBelow state'

/-- **A run keeps every uncounted object uncounted.** Every run of the counted runtime model whose
primitives keep uncounted objects (`Primitives.KeepsUncounted`), of `DelFree` code in a `DelFree`
join environment from a state below its heap frontier, ends in a state below its heap frontier where
every uncounted object of the first state is uncounted, and it is a run under every call relation
that contains the calls of the primitives from the states below their heap frontier that keep the
uncounted objects of the first state. The steps that the model defines keep them: writes and
projections keep the heap, a constructor allocation writes only the frontier
(`State.allocateConstructor_keepsUncounted`), an increment keeps `.uncounted`
(`Increment.keepsUncounted`), and field and tag updates keep the counts
(`State.replaceObject_keepsBelow`). It holds for every program and run (`Exec.keeps`). -/
theorem _root_.CertiLean.Exec.keepsUncounted {primitives : Primitives}
    (primitivesKeep : primitives.KeepsUncounted)
    {joins : JoinEnv} {state : State} {code : Code .impure} {result : ExecResult (model primitives)}
    (execution : Exec (model primitives) joins state code result) (free : DelFree code)
    (joinsFree : joins.DelFree) (bounded : state.HeapBelowNext) :
    (State.HeapBelowNext result.state ∧ State.KeepsUncounted state result.state) ∧
      ∀ calls : Source.CallRel (model primitives),
        (∀ name values later after value, later.HeapBelowNext → state.KeepsUncounted later →
          primitives.call name values later after value → calls name values later after value) →
        Exec (Source.withCall (model primitives) calls) joins state code
          (Source.ExecResult.withCall (model primitives) calls result) := by
  have refl : ∀ state : State, state.KeepsUncounted state :=
    fun _ _ object lookup uncounted => ⟨object, lookup, uncounted⟩
  have same : ∀ {state : State}, state.KeepsBelow state := State.keepsBelow_refl _
  refine CertiLean.Exec.keeps (rt := model primitives) State.HeapBelowNext State.KeepsUncounted
    refl
    (fun first second address object lookup uncounted =>
      have ⟨_, lookup', uncounted'⟩ := first address object lookup uncounted
      second address _ lookup' uncounted')
    (fun _ _ bounded => ⟨bounded, refl _⟩) ?_
    (fun set => by cases set; exact State.replaceObject_keepsBelow ‹_› (by
      unfold HeapObject.withObjectField; split <;> rfl))
    (fun set => by cases set; exact State.replaceObject_keepsBelow ‹_› (by
      unfold HeapObject.withUSizeField; split <;> rfl))
    (fun set => by cases set; exact State.replaceObject_keepsBelow ‹_› (by
      unfold HeapObject.withScalarBytes; split <;> rfl))
    (fun set => by cases set; exact State.replaceObject_keepsBelow ‹_› (by rfl))
    (fun step bounded => ⟨by
      cases step with
      | persistent | taggedChecked => exact bounded
      | heap lookup => exact State.replaceObject_heapBelowNext _ _ _ _ bounded lookup,
      Increment.keepsUncounted step⟩)
    (fun step => primitivesKeep.decrement step) execution (.inr ⟨free, joinsFree⟩) bounded
  intro state type value state' result evaluated
  cases evaluated with
  | literal step => exact primitivesKeep.literal step
  | erased => exact same
  | closureApply _ _ step => exact primitivesKeep.applyClosure step
  | constructor _ allocation =>
      show state.KeepsBelow state'
      change ConstructorAllocation _ _ _ _ _ at allocation
      unfold ConstructorAllocation at allocation
      split at allocation
      · rw [allocation.1]
        exact same
      · intro bounded
        have equal : (state.allocateConstructor _ _).1 = state' := congrArg Prod.fst allocation
        rw [← equal]
        exact ⟨State.allocate_heapBelowNext _ _ bounded,
          State.allocateConstructor_keepsUncounted bounded⟩
  | objectProjection _ projection => rw [ObjectProjection.preservesState projection]; exact same
  | usizeProjection _ projection => rw [USizeProjection.preservesState projection]; exact same
  | scalarProjection _ projection => rw [ScalarProjection.preservesState projection]; exact same
  | fullApply _ step => exact primitivesKeep.call step
  | partialApply _ step => exact primitivesKeep.partialApply step
  | reset _ step => exact primitivesKeep.reset step
  | reuse _ _ step => exact primitivesKeep.reuse step
  | box _ step => exact primitivesKeep.box step
  | unbox _ step => exact primitivesKeep.unbox step
  | isShared _ step => rw [IsShared.preservesState step]; exact same

/-- **A run keeps every persistent value persistent**: at `Exec.keepsUncounted`, a persistent
value of the first state of a run is persistent in its last state (`State.Persistent.of_keeps`). -/
theorem _root_.CertiLean.Exec.persistent {primitives : Primitives}
    (primitivesKeep : primitives.KeepsUncounted)
    {joins : JoinEnv} {state : State} {code : Code .impure} {result : ExecResult (model primitives)}
    (execution : Exec (model primitives) joins state code result) (free : DelFree code)
    (joinsFree : joins.DelFree) (bounded : state.HeapBelowNext) {value : Value}
    (persistent : state.Persistent value) :
    State.Persistent result.state value :=
  persistent.of_keeps (execution.keepsUncounted primitivesKeep free joinsFree bounded).1.2

/-! ## Decrements keep uncounted objects -/

/-- The release of one constructor field keeps every uncounted object uncounted: the release of
the child keeps it (`SynchronousRelease.heap_uncounted`), and the field update keeps the count. -/
theorem ConstructorReleaseField.keepsUncounted {address : Address} {index : Nat}
    {state later : State} (field : ConstructorReleaseField address index state later) :
    state.KeepsUncounted later := by
  intro candidate object lookup uncounted
  cases field with
  | intro _ _ _ release releasedLookup _ _ =>
      have kept := release.heap_uncounted lookup uncounted
      by_cases same : candidate = address
      · subst same
        obtain rfl := Option.some.inj (releasedLookup.symm.trans kept)
        refine ⟨_, by simp [State.replaceObject]; rfl, ?_⟩
        rw [← uncounted]
        unfold HeapObject.withObjectField
        split <;> rfl
      · exact ⟨object, by simpa [State.replaceObject, Heap.insert, same] using kept, uncounted⟩

/-- The release of a prefix of constructor fields keeps every uncounted object uncounted. -/
theorem ConstructorReleaseFields.keepsUncounted {address : Address} {start count : Nat}
    {state later : State} (fields : ConstructorReleaseFields address start count state later) :
    state.KeepsUncounted later := by
  induction fields with
  | zero => exact fun _ object lookup uncounted => ⟨object, lookup, uncounted⟩
  | succ field _ next =>
      intro candidate object lookup uncounted
      obtain ⟨middle, middleLookup, middleUncounted⟩ :=
        field.keepsUncounted candidate object lookup uncounted
      exact next candidate middle middleLookup middleUncounted

/-- **A reference decrement keeps every uncounted object uncounted.** A release keeps it
(`SynchronousRelease.heap_uncounted`), and the object that the exclusive path of a known
decrement frees is exclusive, so it is not uncounted. -/
theorem ReferenceDecrement.keepsUncounted {value : Value} {count : Nat}
    {check persistent : Bool} {objects : Option Nat} {state later : State}
    (step : ReferenceDecrement value count check persistent objects state later) :
    state.KeepsUncounted later := by
  intro candidate object lookup uncounted
  cases step with
  | persistent | taggedChecked => exact ⟨object, lookup, uncounted⟩
  | genericHeap _ release | knownShared _ _ _ release =>
      exact ⟨object, release.heap_uncounted lookup uncounted, uncounted⟩
  | knownExclusive _ exclusiveLookup _ references _ fields =>
      have different : ∀ {erased : Address} {exclusive : HeapObject},
          state.heap erased = some exclusive →
            exclusive.header.references = .singleThreaded 1 → candidate ≠ erased := by
        rintro erased exclusive found single rfl
        rw [lookup] at found
        cases found
        rw [uncounted] at single
        cases single
      obtain ⟨kept, keptLookup, keptUncounted⟩ :=
        fields.keepsUncounted candidate object lookup uncounted
      exact ⟨kept, by
        simpa [State.eraseObject, Heap.erase, different exclusiveLookup references] using
          keptLookup, keptUncounted⟩

/-- The release of a prefix of constructor fields keeps the heap below its frontier
(`ConstructorReleaseField.preserves_heapBelowNext`). -/
theorem ConstructorReleaseFields.preserves_heapBelowNext {address : Address} {start count : Nat}
    {state later : State} (fields : ConstructorReleaseFields address start count state later)
    (bounded : state.HeapBelowNext) : later.HeapBelowNext := by
  induction fields with
  | zero => exact bounded
  | succ field _ next => exact next (field.preserves_heapBelowNext bounded)

/-- A reference decrement keeps the heap below its frontier: a release keeps it
(`SynchronousRelease.preserves_heapBelowNext`), and the exclusive path of a known decrement
releases fields and erases one object (`State.eraseObject_heapBelowNext`). -/
theorem ReferenceDecrement.preserves_heapBelowNext {value : Value} {count : Nat}
    {check persistent : Bool} {objects : Option Nat} {state later : State}
    (step : ReferenceDecrement value count check persistent objects state later)
    (bounded : state.HeapBelowNext) : later.HeapBelowNext := by
  cases step with
  | persistent | taggedChecked => exact bounded
  | genericHeap _ release | knownShared _ _ _ release =>
      exact release.preserves_heapBelowNext bounded
  | knownExclusive _ _ _ _ _ fields =>
      exact State.eraseObject_heapBelowNext _ _ (fields.preserves_heapBelowNext bounded)

end CertiLean.Runtime
