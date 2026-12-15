/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.BigFieldsRun

/-!
# Big numbers at a depth of nested constructor objects

A body with checked drops may project a field of a projected field (`q.inner.first`): the local of
the inner object is then itself projected, and is written by a `let`. This module gives every local
a depth and proves, for every program, state and step (not one example), that the steps of such
bodies keep the big numbers at each depth:

* `State.DeepBigAt`: at depth `0` a big number (`State.BigAt`), at depth `depth + 1` an address
  below the frontier whose object has heap fields at depth `depth`; depth `1` is
  `State.BigFieldsAt` (`State.deepBigAt_one`);
* `State.DeepBigAt.kept`: a step that keeps the big numbers below the frontier (`MpzKeptBelow`) and
  the heap fields there (`FieldsKeptBelow`) keeps `State.DeepBigAt` at every depth;
* `ObjectProjection.deepBigAt`: a projection of the object at an address of depth `depth + 1` has
  depth `depth` at each of its heap addresses;
* `State.DeepBig`: the locals of a list of locals and depths read addresses of their depth;
  `State.DeepBig.of_kept` and `State.DeepBig.write` keep it, and at depths `0` and `1` it gives
  `State.DropsBig` and `State.FieldsBig` (`State.DeepBig.fieldsBig`);
* `DeepFieldLet`: a `let` whose value has the depth of its destination at each heap address; a
  projection of a local one depth deeper is one (`DeepFieldLet.of_objectProjection`), so is a
  `BigFieldLet` that writes no projected local (`DeepFieldLet.of_bigFieldLet`), so is a `let` each
  pair of whose destination is a `BigLet` at depth `0` or such a projection
  (`DeepFieldLet.of_depths`), and every
  such `let` keeps the invariant `State.HeapBelowNext ∧ State.DeepBig deep` over primitives that
  keep the big numbers and the heap fields (`State.DeepBig.letPreserves`), with no condition on the
  locals that it writes, and so does every step that keeps the big numbers, the locals and the heap
  fields (`State.KeepsBigBelow.deepBig`);
* `State.DeepParams`, `State.DeepBig.of_enter_bindParams`: the entry of a callee has
  `State.DeepBig deep` from arguments of the depths of its parameters, which the locals of a caller
  at those depths are (`State.DeepBig.deepParams`); `State.BigParams` and
  `State.BigFieldParams` arguments are `State.DeepParams` at depths `0` and `1`
  (`State.DeepParams.of_bigParams`).
-/

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- `state.DeepBigAt depth address`: at depth `0`, `state.BigAt address`; at depth `depth + 1`,
`address` lies below the allocation frontier `state.next` and every heap field
(`HeapObject.HeapField`) of the object of `state` at `address` is `state.DeepBigAt depth`. -/
def State.DeepBigAt (state : State) : Nat → Address → Prop
  | 0, address => state.BigAt address
  | depth + 1, address =>
      address < state.next ∧
        ∀ ⦃object : HeapObject⦄, state.heap address = some object →
          ∀ ⦃field : Address⦄, object.HeapField field → state.DeepBigAt depth field

/-- At depth `1`, `State.DeepBigAt` is `State.BigFieldsAt`. -/
theorem State.deepBigAt_one {state : State} {address : Address} :
    state.DeepBigAt 1 address ↔ state.BigFieldsAt address :=
  Iff.rfl

/-- **A step that keeps the big numbers and the heap fields keeps `State.DeepBigAt`.** At depth
`0` by `State.BigAt.kept`; at depth `depth + 1` the object of `later` at the address has heap fields
of the object of `state` there (`FieldsKeptBelow`), which have depth `depth` in `state`, and so in
`later`. -/
theorem State.DeepBigAt.kept {state later : State} :
    ∀ {depth : Nat} {address : Address}, state.DeepBigAt depth address →
      MpzKeptBelow state later → FieldsKeptBelow state later → later.DeepBigAt depth address
  | 0, _, big, mpz, _ => State.BigAt.kept big mpz
  | _ + 1, _, big, mpz, fields =>
      ⟨Nat.lt_of_lt_of_le big.1 fields.1, fun _ lookup _ field =>
        let ⟨_, beforeLookup, keeps⟩ := fields.2 big.1 lookup
        State.DeepBigAt.kept (big.2 beforeLookup (keeps field)) mpz fields⟩

/-- A local write keeps `State.DeepBigAt`: the write keeps the heap and the frontier. -/
theorem State.DeepBigAt.write {state : State} {depth : Nat} {address : Address}
    (big : state.DeepBigAt depth address) (fvarId : FVarId) (value : Value) :
    (state.write fvarId value).DeepBigAt depth address :=
  big.kept (MpzKeptBelow.refl state) (FieldsKeptBelow.refl state)

/-- **A projection of an object of depth `depth + 1` has depth `depth`.** An object field that a
projection reads from a constructor object at an address of `State.DeepBigAt (depth + 1)` is
`State.DeepBigAt depth` at each of its heap addresses; the projection keeps the state. -/
theorem ObjectProjection.deepBigAt {index depth : Nat} {object : Value} {state later : State}
    {result : Value} (projection : ObjectProjection index object state later result)
    (big : ∀ ⦃address : Address⦄, object = .heap address → state.DeepBigAt (depth + 1) address)
    {field : Address} (heap : result = .heap field) : later.DeepBigAt depth field := by
  cases projection with
  | constructor lookup payload read =>
      subst heap
      exact (big rfl).2 lookup ⟨_, _, _, payload, List.mem_of_getElem? read⟩

/-- `state.DeepBig deep`: every local `objectId` of a pair `(objectId, depth)` of `deep` that
`state` binds to a heap address reads an address `address` with `state.DeepBigAt depth address`. -/
def State.DeepBig (state : State) (deep : List (FVarId × Nat)) : Prop :=
  ∀ ⦃objectId : FVarId⦄ ⦃depth : Nat⦄, (objectId, depth) ∈ deep → ∀ ⦃address : Address⦄,
    state.read objectId = some (.heap address) → state.DeepBigAt depth address

/-- A step from `state` to `later` that keeps the locals of `deep`, the big numbers below the
frontier of `state` (`MpzKeptBelow`) and the heap fields there (`FieldsKeptBelow`) keeps
`State.DeepBig deep` (`State.DeepBigAt.kept`). -/
theorem State.DeepBig.of_kept {deep : List (FVarId × Nat)} {state later : State}
    (big : state.DeepBig deep)
    (reads :
      ∀ ⦃objectId : FVarId⦄ ⦃depth : Nat⦄, (objectId, depth) ∈ deep →
        later.read objectId = state.read objectId)
    (mpz : MpzKeptBelow state later) (fields : FieldsKeptBelow state later) :
    later.DeepBig deep := fun _ _ member _ read =>
  (big member ((reads member).symm.trans read)).kept mpz fields

/-- A local write `fvarId := value` keeps `State.DeepBig deep` when `value` is `State.DeepBigAt
depth` at each of its heap addresses for every pair `(objectId, depth)` of `deep` whose local has
the written name: the write keeps the heap and the frontier. -/
theorem State.DeepBig.write {deep : List (FVarId × Nat)} {state : State}
    (big : state.DeepBig deep) {fvarId : FVarId} {value : Value}
    (written :
      ∀ ⦃objectId : FVarId⦄ ⦃depth : Nat⦄, (objectId, depth) ∈ deep →
        objectId.name = fvarId.name →
          ∀ ⦃address : Address⦄, value = .heap address → state.DeepBigAt depth address) :
    (state.write fvarId value).DeepBig deep := by
  intro objectId depth member address read
  rw [State.read_write] at read
  split at read
  · next same => exact (written member same (Option.some.inj read)).write fvarId value
  · exact (big member read).write fvarId value

/-- **Depths `0` and `1` are the big locals and the projected objects.** A state with
`State.DeepBig` at the locals of `drops` at depth `0` and those of `projected` at depth `1` has
`State.DropsBig drops` and `State.FieldsBig projected` (`State.deepBigAt_one`). -/
theorem State.DeepBig.fieldsBig {drops projected : List FVarId} {state : State}
    (big : state.DeepBig (drops.map (·, 0) ++ projected.map (·, 1))) :
    state.DropsBig drops ∧ state.FieldsBig projected :=
  ⟨fun _ member _ read => big (List.mem_append_left _ (List.mem_map.2 ⟨_, member, rfl⟩)) read,
    fun _ member _ read =>
      State.deepBigAt_one.mp (big (List.mem_append_right _ (List.mem_map.2 ⟨_, member, rfl⟩)) read)⟩

/-- `DeepFieldLet primitives deep declaration`: for every pair `(objectId, depth)` of `deep` whose
local has the name of the destination of the `let` `declaration`, every value that it evaluates to
over `primitives` from a state below its heap frontier with `State.DeepBig deep`, in an evaluated
state below its heap frontier, is `State.DeepBigAt depth` there at each of its heap addresses. -/
def DeepFieldLet (primitives : Primitives) (deep : List (FVarId × Nat))
    (declaration : LetDecl .impure) : Prop :=
  ∀ ⦃objectId : FVarId⦄ ⦃depth : Nat⦄, (objectId, depth) ∈ deep →
    objectId.name = declaration.fvarId.name →
      ∀ ⦃state evaluatedState : State⦄ ⦃value : Value⦄,
        state.HeapBelowNext ∧ state.DeepBig deep →
          EvalLet (model primitives) state declaration.type declaration.value evaluatedState value →
            evaluatedState.HeapBelowNext →
              ∀ ⦃address : Address⦄, value = .heap address → evaluatedState.DeepBigAt depth address

/-- **A projection of a local one depth deeper is a `DeepFieldLet`.** When every pair of `deep` at
the name of the destination has its depth plus one at the projected local, the local reads an
address of that depth (`State.DeepBig`), so the field it projects has the depth of the destination
(`ObjectProjection.deepBigAt`). -/
theorem DeepFieldLet.of_objectProjection {primitives : Primitives} {deep : List (FVarId × Nat)}
    {declaration : LetDecl .impure} {index : Nat} {objectId : FVarId}
    (value_eq : declaration.value = .oproj index objectId)
    (deeper :
      ∀ ⦃written : FVarId⦄ ⦃depth : Nat⦄, (written, depth) ∈ deep →
        written.name = declaration.fvarId.name → (objectId, depth + 1) ∈ deep) :
    DeepFieldLet primitives deep declaration := by
  intro _ _ member same _ _ _ holds evaluation _ _ heap
  rw [value_eq] at evaluation
  obtain ⟨_, read, projection⟩ := (EvalLet.objectProjection_iff _ _ _ _ _ _ _).1 evaluation
  exact ObjectProjection.deepBigAt projection
    (fun _ found => holds.2 (deeper member same) (by subst found; exact read)) heap

/-- **A big-number `let` at depths `0` and `1`.** A `BigFieldLet` whose destination has a name that
no local of `projected` has is a `DeepFieldLet` at the locals of `drops` at depth `0` and those of
`projected` at depth `1` (`State.DeepBig.fieldsBig`). -/
theorem DeepFieldLet.of_bigFieldLet {primitives : Primitives} {drops projected : List FVarId}
    {declaration : LetDecl .impure} (big : BigFieldLet primitives drops projected declaration)
    (fresh : ∀ objectId ∈ projected, objectId.name ≠ declaration.fvarId.name) :
    DeepFieldLet primitives (drops.map (·, 0) ++ projected.map (·, 1)) declaration := by
  intro objectId depth member same state evaluatedState value holds evaluation bounded address heap
  rcases List.mem_append.mp member with dropped | fields
  · obtain ⟨_, found, pairEq⟩ := List.mem_map.mp dropped
    cases pairEq
    exact big found same ⟨holds.1, holds.2.fieldsBig⟩ evaluation bounded heap
  · obtain ⟨_, found, pairEq⟩ := List.mem_map.mp fields
    cases pairEq
    exact absurd same (fresh _ found)

/-- **A `let` at each depth of its destination.** When the locals of `drops` have depth `0` in
`deep` (`zero`), a `let` each pair of `deep` at the name of whose destination has depth `0`, a local
of `drops` and a `BigLet` at `drops`, or is the projection of a local with the depth plus one
(`depths`), is a `DeepFieldLet` at `deep`. -/
theorem DeepFieldLet.of_depths {primitives : Primitives} {deep : List (FVarId × Nat)}
    {drops : List FVarId} {declaration : LetDecl .impure}
    (zero : ∀ ⦃objectId : FVarId⦄, objectId ∈ drops → (objectId, 0) ∈ deep)
    (depths :
      ∀ ⦃written : FVarId⦄ ⦃depth : Nat⦄, (written, depth) ∈ deep →
        written.name = declaration.fvarId.name →
          (depth = 0 ∧ written ∈ drops ∧ BigLet primitives drops declaration) ∨
            ∃ index objectId, declaration.value = .oproj index objectId ∧
              (objectId, depth + 1) ∈ deep) :
    DeepFieldLet primitives deep declaration := by
  intro written depth member same state evaluatedState value holds evaluation bounded address heap
  rcases depths member same with ⟨rfl, dropped, big⟩ | ⟨index, objectId, value_eq, deeper⟩
  · exact big dropped same ⟨holds.1, fun _ found _ read => holds.2 (zero found) read⟩ evaluation
      bounded heap
  · rw [value_eq] at evaluation
    obtain ⟨_, read, projection⟩ := (EvalLet.objectProjection_iff _ _ _ _ _ _ _).1 evaluation
    exact ObjectProjection.deepBigAt projection
      (fun _ found => holds.2 deeper (by subst found; exact read)) heap

/-- A step that keeps the big numbers below the frontier and the locals (`State.KeepsBigBelow`) and
the heap fields below the frontier (`FieldsKeptBelow`) keeps the heap below its frontier and
`State.DeepBig deep` (`State.DeepBig.of_kept`). -/
theorem State.KeepsBigBelow.deepBig {state later : State} (keeps : state.KeepsBigBelow later)
    (fields : state.HeapBelowNext → FieldsKeptBelow state later) {deep : List (FVarId × Nat)}
    (fact : state.HeapBelowNext ∧ state.DeepBig deep) :
    later.HeapBelowNext ∧ later.DeepBig deep :=
  have kept := keeps fact.1
  ⟨kept.1, fact.2.of_kept (fun objectId _ _ => kept.2.2 objectId) kept.2.1 (fields fact.1)⟩

/-- **A `DeepFieldLet` keeps the big numbers at every depth.** Over primitives that keep the big
numbers and the heap fields, every `DeepFieldLet` keeps the heap below its frontier and
`State.DeepBig deep`: its evaluation keeps the locals, the big numbers and the heap fields below the
frontier (`CertiLean.EvalLet.keepsBigBelow`, `CertiLean.EvalLet.fieldsKeptBelow`), and the write
of the destination has the depth of each of its pairs (`State.DeepBig.write`). -/
theorem State.DeepBig.letPreserves {primitives : Primitives}
    (primitivesKeep : primitives.KeepsBig) (fieldsKeep : primitives.KeepsBigFields)
    {deep : List (FVarId × Nat)} {declaration : LetDecl .impure}
    (big : DeepFieldLet primitives deep declaration) :
    CertiLean.CompCert.V318.Concrete.Runtime.LetPreserves
      (fun state => state.HeapBelowNext ∧ state.DeepBig deep) primitives declaration := by
  intro state evaluatedState value holds evaluation
  have kept :=
    (evaluation.keepsBigBelow primitivesKeep).deepBig (evaluation.fieldsKeptBelow fieldsKeep) holds
  exact ⟨kept.1, kept.2.write fun _ _ member same => big member same holds evaluation kept.1⟩

/-- `state.DeepParams deep parameters arguments`: every argument of `arguments` that binds a
parameter of `parameters` (in the order of `List.zip`) with the name of the local of a pair
`(objectId, depth)` of `deep` is `State.DeepBigAt depth` in `state` at each of its heap
addresses. -/
def State.DeepParams (state : State) (deep : List (FVarId × Nat))
    (parameters : List (Param .impure)) (arguments : List Value) : Prop :=
  ∀ pair ∈ parameters.zip arguments, ∀ ⦃objectId : FVarId⦄ ⦃depth : Nat⦄, (objectId, depth) ∈ deep →
    objectId.name = pair.1.fvarId.name → ∀ ⦃address : Address⦄, pair.2 = .heap address →
      state.DeepBigAt depth address

/-- **Binding parameters keeps the big numbers at every depth.** Binding parameters to arguments
that are `State.DeepParams deep` in `state` keeps `State.DeepBig deep`: each write binds an
argument (`State.DeepBig.write`) and keeps the heap and the frontier. -/
theorem State.DeepBig.of_bindParams {primitives : Primitives} {deep : List (FVarId × Nat)} :
    ∀ {parameters : List (Param .impure)} {arguments : List Value} {state bound : State},
      CertiLean.bindParams (model primitives) parameters arguments state = some bound →
      state.DeepBig deep → state.DeepParams deep parameters arguments → bound.DeepBig deep
  | [], [], _, _, binding, big, _ => by
      cases Option.some.inj binding
      exact big
  | [], _ :: _, _, _, binding, _, _ => by simp [CertiLean.bindParams] at binding
  | _ :: _, [], _, _, binding, _, _ => by simp [CertiLean.bindParams] at binding
  | parameter :: _, value :: _, _, _, binding, big, arguments => by
      simp only [CertiLean.bindParams] at binding
      refine State.DeepBig.of_bindParams binding (big.write ?_) ?_
      · intro objectId depth member same address heap
        exact arguments (parameter, value) List.mem_cons_self member same heap
      · intro pair member objectId depth found same address heap
        exact (arguments pair (List.mem_cons_of_mem _ member) found same heap).write _ _

/-- **The entry of a callee has the big numbers at every depth.** Binding parameters to arguments
that are `State.DeepParams deep` in `state`, in the fresh frame `Source.Model.enter state` (no
local), gives `State.DeepBig deep` (`State.DeepBig.of_bindParams`). -/
theorem State.DeepBig.of_enter_bindParams {primitives : Primitives} {deep : List (FVarId × Nat)}
    {parameters : List (Param .impure)} {arguments : List Value} {state bound : State}
    (binding :
      CertiLean.bindParams (model primitives) parameters arguments
        (Source.Model.enter state) = some bound)
    (big : state.DeepParams deep parameters arguments) : bound.DeepBig deep :=
  State.DeepBig.of_bindParams binding
    (fun _ _ _ _ read => by simp [Source.Model.enter, State.read] at read)
    (fun pair member _ _ found same _ heap =>
      (big pair member found same heap).kept (MpzKeptBelow.refl state) (FieldsKeptBelow.refl state))

/-- **The arguments of a call at the depths of the callee's parameters.** In a state with
`State.DeepBig deep`, the values (`EvalArgs`) of arguments each local of which, at a parameter with
the name of the local of a pair `(objectId, depth)` of `callee`, has that depth in `deep`, are
`State.DeepParams callee`: an erased argument is no heap address. -/
theorem State.DeepBig.deepParams {primitives : Primitives} {deep : List (FVarId × Nat)}
    {state : State} (big : state.DeepBig deep) {callee : List (FVarId × Nat)} :
    ∀ {parameters : List (Param .impure)} {arguments : List (Arg .impure)} {values : List Value},
      (∀ pair ∈ parameters.zip arguments, ∀ ⦃objectId : FVarId⦄ ⦃depth : Nat⦄,
        (objectId, depth) ∈ callee → objectId.name = pair.1.fvarId.name →
          ∀ ⦃fvarId : FVarId⦄, pair.2 = .fvar fvarId → (fvarId, depth) ∈ deep) →
      EvalArgs (model primitives) state arguments values →
        state.DeepParams callee parameters values
  | [], _, _, _, _ => fun _ member => nomatch member
  | _ :: _, _, _, _, .nil => fun _ member => nomatch member
  | parameter :: _, _, _, among, .cons .erased rest =>
      fun pair member objectId depth found same address heap => by
        rcases List.mem_cons.1 member with rfl | member
        · cases heap
        · exact big.deepParams (fun pair inZip => among pair (List.mem_cons_of_mem _ inZip)) rest
            pair member found same heap
  | parameter :: _, _, _, among, .cons (.fvar read) rest =>
      fun pair member objectId depth found same address heap => by
        rcases List.mem_cons.1 member with rfl | member
        · cases heap
          exact big (among (parameter, _) List.mem_cons_self found same rfl) read
        · exact big.deepParams (fun pair inZip => among pair (List.mem_cons_of_mem _ inZip)) rest
            pair member found same heap

/-- **Arguments at depths `0` and `1`.** Arguments that are `State.BigParams drops` and
`State.BigFieldParams projected` in `state` are `State.DeepParams` there at the locals of `drops` at
depth `0` and those of `projected` at depth `1`. -/
theorem State.DeepParams.of_bigParams {state : State} {drops projected : List FVarId}
    {parameters : List (Param .impure)} {arguments : List Value}
    (big : state.BigParams drops parameters arguments)
    (fields : state.BigFieldParams projected parameters arguments) :
    state.DeepParams (drops.map (·, 0) ++ projected.map (·, 1)) parameters arguments := by
  intro pair member objectId depth found same address heap
  rcases List.mem_append.mp found with dropped | projectedMember
  · obtain ⟨_, inDrops, pairEq⟩ := List.mem_map.mp dropped
    cases pairEq
    exact big pair member ⟨_, inDrops, same⟩ heap
  · obtain ⟨_, inProjected, pairEq⟩ := List.mem_map.mp projectedMember
    cases pairEq
    exact State.deepBigAt_one.mpr (fields pair member ⟨_, inProjected, same⟩ heap)

end CertiLean.Runtime
