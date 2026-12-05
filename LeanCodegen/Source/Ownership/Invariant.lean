/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Runtime.Ownership
import LeanCodegen.Simulation.Concrete.Heap.Ghost
import LeanCodegen.Simulation.Concrete.Call.Module

/-!
# The ownership invariant between a logical and a counted run

A logical run executes the final impure LCNF under `Source.ghostRC`: `inc`, `dec` and `del` keep
the state, and no object is ever freed. A counted run executes the same code under
`Runtime.model`, with `Increment` for `inc` and `ReferenceDecrement` for `dec`, so objects are
freed when their count drops. This module states the relation between the two states that a
lift of a logical run to a counted run carries, and proves that it is
kept by one step of each construct of code without reset or reuse.

Both runs allocate at `State.next`, and neither the release nor `eraseObject` lowers it, so the
two runs give each object the same address: the address renaming is the identity
for code without reuse, and values are related by equality.

* `Rel logical counted`: the counted state is a count erasure of the logical one
  (`State.CountErasure`: same locals, and every counted object is the logical object at the same
  address with its count replaced) with the same `next`.
* `Entry tokens logical counted`: `Rel`, every counted object lies below `next`, the owned
  references `tokens` together with the heap edges stay within each count (`State.Covers`), and
  every object a token points to is present in the counted heap.
* `Entry.refl`: a counted state that covers `tokens` is related to itself.
* Per construct, from `Entry` before the step:
  - reads, argument evaluation and `bindParams` give the same values and keep `Entry`
    (`Rel.read`, `Rel.evalArgs`, `Entry.write`, `Entry.bindParams`);
  - object projections of a present object have a counted step with the same result
    (`Rel.objectProjection`);
  - `cases` on a present object reads the same tag (`Rel.caseTag?_eq`), so both runs take the
    same alternative;
  - allocation gives the same address on both sides and keeps `Rel` (`Rel.allocate`);
  - `inc` of a present object has a counted step (`Increment.exists_of_heap_isSome`), and the
    counted state after it covers the tokens with the new references added (`Entry.increment`);
  - every counted `dec` with no known object count, of a token, keeps `Entry` for the remaining
    tokens (`Entry.decrement`); the release frees no object that a remaining token points to.
* `Entry.exec_return`, `Entry.exec_objectProjection`, `Entry.exec_cases`, `Entry.exec_jump`,
  `Entry.exec_increment` and `Entry.exec_decrement` package these as one step of a logical run.
* `Entry.lift` (for the fragment without `dec`): every logical run of code in `Fragment`
  (`return`, `unreachable`, `let x := y.i`, join points, `jmp`, `cases` and checked `inc` that is
  not persistent), with the bodies of all join points in `Fragment`, lifts from every `Entry`
  whose counted state is `Present` (locals and constructor fields are tagged values or present
  objects) to a counted run of the same code with the same outcome (`Lifted`), and `Entry`
  holds at the end with the tokens that the `inc`s add.

* `Releasable.exists_release` (termination of the release cascade): from a state whose objects
  lie below `next`, that covers its roots and worklist (`State.Covers`), whose objects all have
  synchronous children that are tagged values or present objects, and whose worklist entries are
  tagged values or present objects (`Releasable`), the synchronous release reaches the empty
  worklist, and the released state is again `Releasable` for the roots. The measure is the
  number of present objects below `next` (`presentCountUpTo`), then the length of the worklist.
* `Entry.exists_decrement`: in such a heap, the first token of an `Entry`, when it is an object
  (checked when it is tagged), has a counted `dec` by one with no known object count, after which
  the state is `Releasable` for the remaining tokens; `Entry.decrement` gives `Entry` after it,
  and `Entry.exec_decrement` packages the step of a logical run.
* `Entry.perm`: `Entry` does not depend on the order of the tokens.
* `Entry.lift_final` (for `dec` at the end of a run): every logical run of `Final pending
  code` (`dec x 1 c` steps, not persistent and with no known object count, of the variables of
  `pending` in order, then `return` or `unreachable`) lifts to a counted run under the concrete
  `dec` with the same outcome, when the variables of `pending` hold objects whose values are
  tokens, and every counted object has synchronous children that are tagged values or present
  objects. The counted run frees the objects whose counts drop to zero.
* `Entry.lift_fragmentFinal` (for `Fragment` code whose `return`s and `unreachable`s follow
  `dec`s): every logical run of `FragmentFinal pending code` (`Fragment` constructs whose leaves
  are `Final pending`, with no `let` over a variable of `pending`, and join point bodies in
  `FragmentFinal []`) lifts from every `Entry` whose counted state is `Present` and
  `ChildrenPresent`, when the variables of `pending` hold objects whose values, with `rest`, are
  the tokens up to order. The `inc`s of the prefix add tokens to `rest`.
  `Entry.lift_fragmentFinal_closeCalls` states it under the closed model of a module
  (`Primitives.closeCalls`) with the concrete `dec`.

Not proved here: the lift of runs with a `dec` before code other than `dec`, `return` and
`unreachable`, which needs the liveness of the locals that are read after a `dec` (the borrowed
values and their backers); the connection from the checker's acceptance to the premises on
`pending` and the tokens, which are hypotheses here; `dec` in join point bodies; the
known-object `dec` of an exclusive cell; `del`; reset and reuse; constructor allocation and calls
inside a lifted run; checked `inc` of a scalar and unchecked `inc`, which need the types of the
locals.
-/

namespace LeanCodegen.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open LeanCodegen.Runtime

/-- The counted state `counted` is a count erasure of the logical state `logical`
(`State.CountErasure`) and both allocate next at the same address. -/
structure Rel (logical counted : Runtime.State) : Prop where
  erasure : counted.CountErasure logical
  next : counted.next = logical.next

/-- `Rel logical counted`, every counted object lies below `next`, the owned references
`tokens` and the heap edges stay within each count (`State.Covers counted tokens []`), and every
object that a token points to is present in the counted heap. -/
structure Entry (tokens : List Runtime.Value) (logical counted : Runtime.State) : Prop where
  rel : Rel logical counted
  below : counted.HeapBelowNext
  covers : counted.Covers tokens []
  live : ∀ address, Runtime.Value.heap address ∈ tokens → (counted.heap address).isSome

/-- Every state is related to itself. -/
theorem Rel.refl (state : Runtime.State) : Rel state state :=
  ⟨.refl state, rfl⟩

/-- A counted state whose objects lie below `next`, that covers `tokens`, and in which every
token points to a present object is related to itself. -/
theorem Entry.refl {tokens : List Runtime.Value} {state : Runtime.State}
    (hbelow : state.HeapBelowNext) (hcovers : state.Covers tokens [])
    (hlive : ∀ address, Runtime.Value.heap address ∈ tokens → (state.heap address).isSome) :
    Entry tokens state state :=
  ⟨.refl state, hbelow, hcovers, hlive⟩

/-- Related states read the same value. -/
theorem Rel.read {logical counted : Runtime.State} (hrel : Rel logical counted)
    (fvarId : FVarId) : counted.read fvarId = logical.read fvarId :=
  hrel.erasure.read fvarId

/-- Arguments that evaluate in the logical state under `ghostRC` evaluate to the same values in a
related counted state, for every two primitive sets. -/
theorem Rel.evalArgs {primitives primitives' : Primitives} {logical counted : Runtime.State}
    (hrel : Rel logical counted) :
    ∀ {arguments : List (Arg .impure)} {values : List Runtime.Value},
      EvalArgs (ghostRC (model primitives)) logical arguments values →
        EvalArgs (model primitives') counted arguments values
  | _, _, .nil => .nil
  | _, _, .cons (.erased) tail => .cons .erased (hrel.evalArgs tail)
  | _, _, .cons (.fvar read) tail =>
      .cons (.fvar ((hrel.read _).trans read)) (hrel.evalArgs tail)

/-- Writing the same value into a local keeps `Entry`. -/
theorem Entry.write {tokens : List Runtime.Value} {logical counted : Runtime.State}
    (hentry : Entry tokens logical counted) (fvarId : FVarId) (value : Runtime.Value) :
    Entry tokens (logical.write fvarId value) (counted.write fvarId value) :=
  ⟨⟨hentry.rel.erasure.write fvarId value, hentry.rel.next⟩, hentry.below, hentry.covers,
    hentry.live⟩

/-- Binding parameters in the logical state under `ghostRC` binds them in a related counted state,
for every two primitive sets, and keeps `Entry`. -/
theorem Entry.bindParams {primitives primitives' : Primitives} {tokens : List Runtime.Value} :
    ∀ {parameters : List (Param .impure)} {arguments : List Runtime.Value}
      {logical counted bound : Runtime.State},
      Entry tokens logical counted →
        LeanCodegen.bindParams (ghostRC (model primitives)) parameters arguments logical =
            some bound →
          ∃ countedBound,
            LeanCodegen.bindParams (model primitives') parameters arguments counted =
                some countedBound ∧
              Entry tokens bound countedBound
  | [], [], _, _, _, hentry, binding => by
      cases Option.some.inj binding
      exact ⟨_, rfl, hentry⟩
  | [], _ :: _, _, _, _, _, binding => by simp [LeanCodegen.bindParams] at binding
  | _ :: _, [], _, _, _, _, binding => by simp [LeanCodegen.bindParams] at binding
  | parameter :: _, value :: _, _, _, _, hentry, binding => by
      simp only [LeanCodegen.bindParams] at binding ⊢
      exact Entry.bindParams (hentry.write parameter.fvarId value) binding

/-- A projection from an object of the logical state is the same projection from a related
counted state in which the object is present. -/
theorem Rel.objectProjection {index : Nat} {value result : Runtime.Value}
    {logical logical' counted : Runtime.State} (hrel : Rel logical counted)
    (hprojection : ObjectProjection index value logical logical' result)
    (hlive : ∀ address, value = .heap address → (counted.heap address).isSome) :
    ObjectProjection index value counted counted result ∧ logical' = logical := by
  cases hprojection with
  | constructor hlookup hpayload hfield =>
      obtain ⟨object, hcounted⟩ := Option.isSome_iff_exists.mp (hlive _ rfl)
      obtain ⟨references, hlogical⟩ := hrel.erasure.objects _ _ hcounted
      rw [hlookup] at hlogical
      cases hlogical
      exact ⟨.constructor hcounted hpayload hfield, rfl⟩

/-- A value that is not an absent object of the counted state has the same case tag in related
states. -/
theorem Rel.caseTag?_eq {value : Runtime.Value} {logical counted : Runtime.State}
    (hrel : Rel logical counted)
    (hlive : ∀ address, value = .heap address → (counted.heap address).isSome) :
    value.caseTag? counted = value.caseTag? logical := by
  cases value with
  | tagged => rfl
  | scalar => rfl
  | heap address =>
      obtain ⟨object, hcounted⟩ := Option.isSome_iff_exists.mp (hlive _ rfl)
      obtain ⟨references, hlogical⟩ := hrel.erasure.objects _ _ hcounted
      simp [Runtime.Value.caseTag?, hcounted, hlogical, HeapObject.withReferences]

/-- Allocating the same object in related states gives the same value and related states. -/
theorem Rel.allocate {logical counted : Runtime.State} (hrel : Rel logical counted)
    (object : HeapObject) :
    Rel (logical.allocate object).1 (counted.allocate object).1 ∧
      (counted.allocate object).2 = (logical.allocate object).2 := by
  refine ⟨⟨⟨hrel.erasure.locals, fun address found hfound => ?_⟩, ?_⟩, ?_⟩
  · simp only [State.allocate, Heap.insert] at hfound ⊢
    by_cases haddress : address = counted.next
    · simp only [haddress, ↓reduceIte] at hfound
      cases hfound
      have hlogical : address = logical.next := haddress.trans hrel.next
      exact ⟨object.header.references, by simp [hlogical]⟩
    · have hlogical : ¬address = logical.next := hrel.next ▸ haddress
      simp only [haddress, hlogical, ↓reduceIte] at hfound ⊢
      exact hrel.erasure.objects _ _ hfound
  · simp [State.allocate, hrel.next]
  · simp [State.allocate, hrel.next]

/-- A counted `inc` that is not persistent keeps `Entry` with `count` more tokens for the value;
the logical state does not change. -/
theorem Entry.increment {tokens : List Runtime.Value} {logical counted counted' : Runtime.State}
    {value : Runtime.Value} {count : Nat} {check : Bool}
    (hentry : Entry tokens logical counted)
    (hincrement : Increment value count check false counted counted') :
    Entry (List.replicate count value ++ tokens) logical counted' := by
  cases hincrement with
  | taggedChecked payload =>
      refine ⟨hentry.rel, hentry.below, fun address object references hlookup hreferences => ?_,
        fun address hmem => ?_⟩
      · have h := hentry.covers address object references hlookup hreferences
        rw [ownedAddressCount_append, ownedAddressCount_replicate, Value.ownedAddressCount_tagged]
        omega
      · rcases List.mem_append.mp hmem with h | h
        · cases (List.eq_of_mem_replicate h)
        · exact hentry.live address h
  | heap hlookup =>
      rename_i object address
      have hbelow := hentry.below address object hlookup
      refine ⟨⟨(State.CountErasure.replaceReferences hlookup _).trans hentry.rel.erasure,
        hentry.rel.next⟩, ?_, ?_, ?_⟩
      · intro candidate found hfound
        simp only [State.replaceObject, Heap.insert] at hfound
        split at hfound
        · next h => subst h; exact hbelow
        · exact hentry.below candidate found hfound
      · intro candidate found references hfound hreferences
        rw [State.replaceObject_heapOwnedCount _ _ _ object
            (object.withReferences (object.header.references.increment count)) hlookup rfl hbelow,
          ownedAddressCount_append, ownedAddressCount_replicate_heap]
        simp only [State.replaceObject, Heap.insert] at hfound
        split at hfound
        · next h =>
            subst h
            cases hfound
            simp only [HeapObject.withReferences] at hreferences
            obtain ⟨old, hold, rfl⟩ := RefCount.count?_of_increment hreferences
            have h := hentry.covers _ object old hlookup hold
            simp only [↓reduceIte]
            omega
        · next h =>
            have hne : ¬address = candidate := fun h' => h h'.symm
            have h := hentry.covers candidate found references hfound hreferences
            simp only [hne, ↓reduceIte]
            omega
      · intro candidate hmem
        simp only [State.replaceObject, Heap.insert]
        split
        · rfl
        · rcases List.mem_append.mp hmem with h | h
          · next hne => exact absurd (by cases List.eq_of_mem_replicate h; rfl) hne
          · exact hentry.live candidate h

/-- A synchronous release of the first token keeps `Entry` for the remaining tokens: it frees no
object that a remaining token points to. -/
theorem Entry.release {value : Runtime.Value} {tokens : List Runtime.Value}
    {logical counted counted' : Runtime.State} (hentry : Entry (value :: tokens) logical counted)
    (hrelease : SynchronousRelease [value] counted [] counted') :
    Entry tokens logical counted' := by
  have hcovers : counted.Covers tokens [value] := by
    intro address object references hlookup hreferences
    have h := hentry.covers address object references hlookup hreferences
    simp only [ownedAddressCount_cons, ownedAddressCount_nil] at h ⊢
    omega
  have hlive : ∀ address, Runtime.Value.heap address ∈ tokens →
      (counted.heap address).isSome :=
    fun address hmem => hentry.live address (List.mem_cons_of_mem _ hmem)
  exact ⟨⟨hrelease.countErasure.trans hentry.rel.erasure,
      (hrelease.preserves_next).trans hentry.rel.next⟩,
    hrelease.preserves_heapBelowNext hentry.below,
    hrelease.preserves_covers hentry.below hcovers,
    fun address hmem => hrelease.heap_isSome_of_covers hentry.below hcovers hmem
      (hlive address hmem)⟩

/-- A counted `dec` with no known object count of the first token keeps `Entry` for the
remaining tokens. -/
theorem Entry.decrement {value : Runtime.Value} {tokens : List Runtime.Value}
    {logical counted counted' : Runtime.State} {count : Nat} {check : Bool}
    (hentry : Entry (value :: tokens) logical counted)
    (hdecrement : ReferenceDecrement value count check false none counted counted') :
    Entry tokens logical counted' := by
  cases hdecrement with
  | taggedChecked =>
      refine ⟨hentry.rel, hentry.below, fun address object references hlookup hreferences => ?_,
        fun address hmem => hentry.live address (List.mem_cons_of_mem _ hmem)⟩
      have h := hentry.covers address object references hlookup hreferences
      simp only [ownedAddressCount_cons, Value.ownedAddressCount_tagged] at h
      omega
  | genericHeap _ hrelease => exact hentry.release hrelease

/-! ## One step of each construct

Each lemma takes a logical run of one construct under `ghostRC (model primitives)` and an `Entry`
before it. It gives the counted step under `Runtime.model`, the `Entry` after it, the logical run
of the rest, and turns every counted run of the rest into a counted run of the construct. -/

/-- `return x`: both runs return the value of `x`, each with its own state. -/
theorem Entry.exec_return {primitives primitives' : Primitives} {tokens : List Runtime.Value}
    {logical counted : Runtime.State} {joins : JoinEnv} {fvarId : FVarId}
    {result : ExecResult (ghostRC (model primitives))}
    (hentry : Entry tokens logical counted)
    (hexec : Exec (ghostRC (model primitives)) joins logical (.return fvarId) result) :
    ∃ value, logical.read fvarId = some value ∧ result = .returned value logical ∧
      Exec (model primitives') joins counted (.return fvarId) (.returned value counted) := by
  obtain ⟨value, hread, rfl⟩ := (Exec.return_iff _ _ _ _ _).mp hexec
  exact ⟨value, hread, rfl, .return ((hentry.rel.read fvarId).trans hread)⟩

/-- `let x := y.i; next`: when the value of `y` is not an object absent from the counted state,
the counted run projects the same field, and `Entry` holds after both runs bind `x` to it. -/
theorem Entry.exec_objectProjection {primitives primitives' : Primitives}
    {tokens : List Runtime.Value} {logical counted : Runtime.State} {joins : JoinEnv}
    {decl : LetDecl .impure} {index : Nat} {object : FVarId} {next : Code .impure}
    {result : ExecResult (ghostRC (model primitives))}
    (hentry : Entry tokens logical counted) (hdecl : decl.value = .oproj index object)
    (hexec : Exec (ghostRC (model primitives)) joins logical (.let decl next) result)
    (hlive : ∀ address, logical.read object = some (.heap address) →
      (counted.heap address).isSome) :
    ∃ value, Entry tokens (logical.write decl.fvarId value) (counted.write decl.fvarId value) ∧
      Exec (ghostRC (model primitives)) joins (logical.write decl.fvarId value) next result ∧
      ∀ resultC, Exec (model primitives') joins (counted.write decl.fvarId value) next resultC →
        Exec (model primitives') joins counted (.let decl next) resultC := by
  obtain ⟨logical', value, hvalue, hnext⟩ := (Exec.let_iff _ _ _ _ _ _).mp hexec
  rw [hdecl] at hvalue
  obtain ⟨objectValue, hobject, hprojection⟩ :=
    (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp hvalue
  obtain ⟨hcounted, rfl⟩ := hentry.rel.objectProjection hprojection
    (fun address h => hlive address (h ▸ hobject))
  refine ⟨value, hentry.write decl.fvarId value, hnext, fun _ hrun => .letStep ?_ hrun⟩
  rw [hdecl]
  exact (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mpr
    ⟨objectValue, (hentry.rel.read object).trans hobject, hcounted⟩

/-- `cases x`: when the value of `x` is not an object absent from the counted state, the counted
run reads the same tag and takes the same alternative, from the same states. -/
theorem Entry.exec_cases {primitives primitives' : Primitives} {tokens : List Runtime.Value}
    {logical counted : Runtime.State} {joins : JoinEnv} {cases : Cases .impure}
    {result : ExecResult (ghostRC (model primitives))}
    (hentry : Entry tokens logical counted)
    (hexec : Exec (ghostRC (model primitives)) joins logical (.cases cases) result)
    (hlive : ∀ address, logical.read cases.discr = some (.heap address) →
      (counted.heap address).isSome) :
    ∃ body, Exec (ghostRC (model primitives)) joins logical body result ∧
      ∀ resultC, Exec (model primitives') joins counted body resultC →
        Exec (model primitives') joins counted (.cases cases) resultC := by
  obtain ⟨discr, tag, body, hdiscr, htag, hselect, hbody⟩ :=
    (Exec.cases_iff _ _ _ _ _).mp hexec
  have htag' : discr.caseTag? counted = some tag :=
    (hentry.rel.caseTag?_eq (fun address h => hlive address (h ▸ hdiscr))).trans htag
  exact ⟨body, hbody, fun _ hrun =>
    .cases ((hentry.rel.read _).trans hdiscr) htag' hselect hrun⟩

/-- `jmp j args`: the counted run binds the same values to the parameters of `j`, and `Entry`
holds with the same tokens at the body of `j`. -/
theorem Entry.exec_jump {primitives primitives' : Primitives} {tokens : List Runtime.Value}
    {logical counted : Runtime.State} {joins : JoinEnv} {fvarId : FVarId}
    {args : Array (Arg .impure)} {result : ExecResult (ghostRC (model primitives))}
    (hentry : Entry tokens logical counted)
    (hexec : Exec (ghostRC (model primitives)) joins logical (.jmp fvarId args) result) :
    ∃ decl logical' counted', joins fvarId = some decl ∧ Entry tokens logical' counted' ∧
      Exec (ghostRC (model primitives)) joins logical' decl.value result ∧
      ∀ resultC, Exec (model primitives') joins counted' decl.value resultC →
        Exec (model primitives') joins counted (.jmp fvarId args) resultC := by
  obtain ⟨decl, values, logical', hjoin, hargs, hbind, hbody⟩ :=
    (Exec.jump_iff _ _ _ _ _ _).mp hexec
  obtain ⟨counted', hbind', hentry'⟩ :=
    Entry.bindParams (primitives' := primitives') hentry hbind
  exact ⟨decl, logical', counted', hjoin, hentry', hbody, fun _ hrun =>
    .jump hjoin (hentry.rel.evalArgs hargs) hbind' hrun⟩

/-- `inc x n c; next`, not persistent: when the value of `x` is an object present in the counted
state, or a tagged value and the `inc` is checked, the counted run takes the `inc`, `Entry`
holds with `n` more tokens for the value, and the logical run continues from the same state. -/
theorem Entry.exec_increment {primitives primitives' : Primitives} {tokens : List Runtime.Value}
    {logical counted : Runtime.State} {joins : JoinEnv} {fvarId : FVarId} {count : Nat}
    {check : Bool} {next : Code .impure} {result : ExecResult (ghostRC (model primitives))}
    (hentry : Entry tokens logical counted)
    (hexec : Exec (ghostRC (model primitives)) joins logical
      (.inc fvarId count check false next) result)
    (hvalue : ∀ value, logical.read fvarId = some value →
      (∃ address, value = .heap address ∧ (counted.heap address).isSome) ∨
        (∃ payload, value = .tagged payload ∧ check = true)) :
    ∃ value counted', logical.read fvarId = some value ∧
      Entry (List.replicate count value ++ tokens) logical counted' ∧
      Exec (ghostRC (model primitives)) joins logical next result ∧
      ∀ resultC, Exec (model primitives') joins counted' next resultC →
        Exec (model primitives') joins counted (.inc fvarId count check false next) resultC := by
  obtain ⟨value, logical', hread, hghost, hnext⟩ :=
    (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp hexec
  have hsame : logical' = logical := hghost
  rw [hsame] at hnext
  have hstep : ∃ counted', Increment value count check false counted counted' := by
    rcases hvalue value hread with ⟨address, rfl, hlive⟩ | ⟨payload, rfl, rfl⟩
    · exact Increment.exists_of_heap_isSome hlive count check
    · exact ⟨counted, .taggedChecked payload count counted⟩
  obtain ⟨counted', hstep⟩ := hstep
  exact ⟨value, counted', hread, hentry.increment hstep, hnext, fun _ hrun =>
    .increment ((hentry.rel.read fvarId).trans hread) hstep hrun⟩

/-- `dec x n c; next`, not persistent and with no known object count, of the first token: given
the counted decrement, `Entry` holds for the remaining tokens, and the logical run continues
from the same state. The counted model is `Runtime.model` with the concrete `dec`. -/
theorem Entry.exec_decrement {primitives primitives' : Primitives} {value : Runtime.Value}
    {tokens : List Runtime.Value} {logical counted counted' : Runtime.State} {joins : JoinEnv}
    {fvarId : FVarId} {count : Nat} {check : Bool} {next : Code .impure}
    {result : ExecResult (ghostRC (model primitives))}
    (hentry : Entry (value :: tokens) logical counted)
    (hexec : Exec (ghostRC (model primitives)) joins logical
      (.dec fvarId count check false none next) result)
    (hread : logical.read fvarId = some value)
    (hdecrement : ReferenceDecrement value count check false none counted counted') :
    Entry tokens logical counted' ∧ Exec (ghostRC (model primitives)) joins logical next result ∧
      ∀ resultC,
        Exec (model primitives'.withConcreteReferenceEffects) joins counted' next resultC →
          Exec (model primitives'.withConcreteReferenceEffects) joins counted
            (.dec fvarId count check false none next) resultC := by
  obtain ⟨_, logical', _, hghost, hnext⟩ :=
    (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp hexec
  have hsame : logical' = logical := hghost
  rw [hsame] at hnext
  exact ⟨hentry.decrement hdecrement, hnext, fun _ hrun =>
    .decrement ((hentry.rel.read fvarId).trans hread) hdecrement hrun⟩

/-! ## The lift of a whole run without `dec`

The fragment `Fragment` has `return`, `unreachable`, `let x := y.i`, join points, `jmp`, `cases`
and checked `inc` that is not persistent. Its runs free nothing, so the counted run needs only
that locals and constructor fields hold tagged values or present objects (`Present`). -/

/-- `PresentValue state value`: `value` is a tagged value or an object present in `state`. -/
def PresentValue (state : Runtime.State) : Runtime.Value → Prop
  | .tagged _ => True
  | .heap address => (state.heap address).isSome
  | .scalar _ => False

/-- Every local of `state` and every object field of a constructor cell of `state` is a tagged
value or an object present in `state`. -/
structure Present (state : Runtime.State) : Prop where
  locals : ∀ fvarId value, state.read fvarId = some value → PresentValue state value
  fields : ∀ address object (fields : List Runtime.Value) usizeFields scalarBytes,
    state.heap address = some object →
      object.payload = .constructor fields usizeFields scalarBytes →
        ∀ value ∈ fields, PresentValue state value

/-- The code of the fragment without `dec`: `return`, `unreachable`, `let x := y.i`, join points
whose bodies are in the fragment, `jmp`, `cases` whose alternatives are in the fragment, and
checked `inc` that is not persistent. -/
inductive Fragment : Code .impure → Prop where
  | return (fvarId : FVarId) : Fragment (.return fvarId)
  | unreach (type : Expr) : Fragment (.unreach type)
  | objectProjection {decl : LetDecl .impure} {index : Nat} {object : FVarId}
      {next : Code .impure} (hdecl : decl.value = .oproj index object) (hnext : Fragment next) :
      Fragment (.let decl next)
  | joinPoint {decl : FunDecl .impure} {next : Code .impure} (hvalue : Fragment decl.value)
      (hnext : Fragment next) : Fragment (.jp decl next)
  | jump (fvarId : FVarId) (args : Array (Arg .impure)) : Fragment (.jmp fvarId args)
  | cases {cases : Cases .impure} (halts : ∀ alt ∈ cases.alts.toList, Fragment alt.getCode) :
      Fragment (.cases cases)
  | increment {fvarId : FVarId} {count : Nat} {next : Code .impure} (hnext : Fragment next) :
      Fragment (.inc fvarId count true false next)

/-- A value that is present in a state is present after a counted `inc`. -/
theorem PresentValue.increment {state state' : Runtime.State} {value value' : Runtime.Value}
    {count : Nat} {check persistent : Bool}
    (hincrement : Increment value' count check persistent state state')
    (hpresent : PresentValue state value) : PresentValue state' value := by
  cases value with
  | tagged => trivial
  | scalar => exact hpresent.elim
  | heap target =>
      change (state'.heap target).isSome
      change (state.heap target).isSome at hpresent
      cases hincrement with
      | persistent => exact hpresent
      | taggedChecked => exact hpresent
      | heap hlookup =>
          rename_i object address
          simp only [State.replaceObject, Heap.insert]
          by_cases htarget : target = address
          · simp [htarget]
          · simpa [htarget] using hpresent

/-- A counted `inc` keeps `Present`. -/
theorem Present.increment {state state' : Runtime.State} {value : Runtime.Value} {count : Nat}
    {check persistent : Bool} (hpresent : Present state)
    (hincrement : Increment value count check persistent state state') : Present state' := by
  refine ⟨fun fvarId value' hread => ?_, fun address object fields usizeFields scalarBytes
    hlookup hpayload value' hmem => ?_⟩
  · rw [Increment.preserves_read _ _ _ _ _ _ hincrement] at hread
    exact (hpresent.locals fvarId value' hread).increment hincrement
  · obtain ⟨references, hlookup'⟩ := hincrement.countErasure.objects address object hlookup
    exact (hpresent.fields address _ fields usizeFields scalarBytes hlookup' hpayload value'
      hmem).increment hincrement

/-- Writing a present value into a local keeps `Present`. -/
theorem Present.write {state : Runtime.State} (hpresent : Present state) (fvarId : FVarId)
    {value : Runtime.Value} (hvalue : PresentValue state value) :
    Present (state.write fvarId value) := by
  refine ⟨fun candidate value' hread => ?_, hpresent.fields⟩
  simp only [State.read, State.write] at hread
  split at hread
  · cases hread
    exact hvalue
  · exact hpresent.locals candidate value' hread

/-- Binding present values keeps `Present`. -/
theorem Present.bindParams {primitives : Primitives} :
    ∀ {parameters : List (Param .impure)} {values : List Runtime.Value}
      {state bound : Runtime.State},
      Present state → (∀ value ∈ values, PresentValue state value) →
        LeanCodegen.bindParams (model primitives) parameters values state = some bound →
          Present bound
  | [], [], _, _, hpresent, _, binding => by
      cases Option.some.inj binding
      exact hpresent
  | [], _ :: _, _, _, _, _, binding => by simp [LeanCodegen.bindParams] at binding
  | _ :: _, [], _, _, _, _, binding => by simp [LeanCodegen.bindParams] at binding
  | parameter :: _, value :: _, _, _, hpresent, hvalues, binding => by
      simp only [LeanCodegen.bindParams] at binding
      exact Present.bindParams (hpresent.write parameter.fvarId
        (hvalues value (List.mem_cons_self ..)))
        (fun value' hmem => hvalues value' (List.mem_cons_of_mem _ hmem)) binding

/-- The values of arguments are present when the locals are. -/
theorem Present.evalArgs {primitives : Primitives} {state : Runtime.State}
    (hpresent : Present state) :
    ∀ {arguments : List (Arg .impure)} {values : List Runtime.Value},
      EvalArgs (model primitives) state arguments values →
        ∀ value ∈ values, PresentValue state value
  | _, _, .nil => fun _ hmem => by cases hmem
  | _, _, .cons harg htail => fun value hmem => by
      cases hmem with
      | head =>
          cases harg with
          | erased => trivial
          | fvar hread => exact hpresent.locals _ _ hread
      | tail _ hmem => exact hpresent.evalArgs htail value hmem

/-- A field projected from a present state is present. -/
theorem Present.objectProjection {index : Nat} {value result : Runtime.Value}
    {state : Runtime.State} (hpresent : Present state)
    (hprojection : ObjectProjection index value state state result) :
    PresentValue state result := by
  cases hprojection with
  | constructor hlookup hpayload hfield =>
      exact hpresent.fields _ _ _ _ _ hlookup hpayload result (List.mem_of_getElem? hfield)

/-- `Lifted result resultC`: both runs return the same value, or both reach `unreachable`, and
`Entry` holds at the end with some tokens added in front of `tokens`. -/
def Lifted {primitives primitives' : Primitives} (tokens : List Runtime.Value) :
    ExecResult (ghostRC (model primitives)) → ExecResult (model primitives') → Prop
  | .returned value logical, .returned value' counted =>
      value' = value ∧ ∃ added, Entry (added ++ tokens) logical counted
  | .unreachable logical, .unreachable counted => ∃ added, Entry (added ++ tokens) logical counted
  | _, _ => False

/-- `Lifted` for more tokens is `Lifted` for fewer tokens. -/
theorem Lifted.append {primitives primitives' : Primitives} {tokens extra : List Runtime.Value}
    {result : ExecResult (ghostRC (model primitives))} {resultC : ExecResult (model primitives')}
    (hlifted : Lifted (extra ++ tokens) result resultC) : Lifted tokens result resultC := by
  match result, resultC, hlifted with
  | .returned _ _, .returned _ _, ⟨hvalue, added, hentry⟩ =>
      exact ⟨hvalue, added ++ extra, by rwa [List.append_assoc]⟩
  | .unreachable _, .unreachable _, ⟨added, hentry⟩ =>
      exact ⟨added ++ extra, by rwa [List.append_assoc]⟩

/-- For the fragment without `dec`: every logical run under `ghostRC (model primitives)` of
code in `Fragment`, with the bodies of all join points in `Fragment`, lifts from every `Entry`
whose counted state is `Present` to a counted run under `Runtime.model primitives'` of the same
code that returns the same value (or reaches `unreachable`), with `Entry` at the end for the
tokens in front of `tokens` that the `inc`s add. -/
theorem Entry.lift {primitives primitives' : Primitives} {joins : JoinEnv}
    {logical : (ghostRC (model primitives)).State} {code : Code .impure}
    {result : ExecResult (ghostRC (model primitives))}
    (hexec : Exec (ghostRC (model primitives)) joins logical code result)
    (hcode : Fragment code)
    (hjoins : ∀ fvarId decl, joins fvarId = some decl → Fragment decl.value)
    {tokens : List Runtime.Value} {counted : Runtime.State}
    (hentry : Entry tokens logical counted) (hpresent : Present counted) :
    ∃ resultC, Exec (model primitives') joins counted code resultC ∧
      Lifted tokens result resultC := by
  induction hexec generalizing tokens counted with
  | @letStep state state' value joins next result decl hvalue hnext ih =>
      cases hcode with
      | objectProjection hdecl hnext' =>
          rw [hdecl] at hvalue
          obtain ⟨objectValue, hobject, hprojection⟩ :=
            (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp hvalue
          have hcountedObject := (hentry.rel.read _).trans hobject
          obtain ⟨hcounted, rfl⟩ := hentry.rel.objectProjection hprojection
            (fun address h => by
              have := hpresent.locals _ _ hcountedObject
              rw [h] at this
              exact this)
          obtain ⟨resultC, hrun, hlifted⟩ := ih hnext' hjoins (hentry.write decl.fvarId value)
            (hpresent.write decl.fvarId (hpresent.objectProjection hcounted))
          refine ⟨resultC, .letStep ?_ hrun, hlifted⟩
          rw [hdecl]
          exact (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mpr ⟨objectValue, hcountedObject,
            hcounted⟩
  | joinPoint hnext ih =>
      cases hcode with
      | joinPoint hvalue hnext' =>
          obtain ⟨resultC, hrun, hlifted⟩ := ih hnext' (fun fvarId decl' hjoin => by
            simp only [JoinEnv.insert] at hjoin
            split at hjoin
            · cases hjoin
              exact hvalue
            · exact hjoins fvarId decl' hjoin) hentry hpresent
          exact ⟨resultC, .joinPoint hrun, hlifted⟩
  | jump hjoin hargs hbind hbody ih =>
      obtain ⟨counted', hbind', hentry'⟩ :=
        Entry.bindParams (primitives' := primitives') hentry hbind
      have hargs' := hentry.rel.evalArgs (primitives' := primitives') hargs
      obtain ⟨resultC, hrun, hlifted⟩ := ih (hjoins _ _ hjoin) hjoins hentry'
        (hpresent.bindParams (hpresent.evalArgs hargs') hbind')
      exact ⟨resultC, .jump hjoin hargs' hbind' hrun, hlifted⟩
  | cases hdiscr htag hselect hbody ih =>
      cases hcode with
      | cases halts =>
          obtain ⟨alt, hmem, rfl⟩ := selectAlt?_mem hselect
          have hcountedDiscr := (hentry.rel.read _).trans hdiscr
          have htag' := (hentry.rel.caseTag?_eq (fun address h => by
            have := hpresent.locals _ _ hcountedDiscr
            rw [h] at this
            exact this)).trans htag
          obtain ⟨resultC, hrun, hlifted⟩ := ih (halts alt hmem) hjoins hentry hpresent
          exact ⟨resultC, .cases hcountedDiscr htag' hselect hrun, hlifted⟩
  | «return» hvalue =>
      exact ⟨_, .return ((hentry.rel.read _).trans hvalue), rfl, [], hentry⟩
  | unreachable =>
      exact ⟨_, .unreachable, [], hentry⟩
  | objectSet => cases hcode
  | usizeSet => cases hcode
  | scalarSet => cases hcode
  | setTag => cases hcode
  | @increment state fvarId value count check persistent state' joins next result hvalue hinc
      hnext ih =>
      cases hcode with
      | increment hnext' =>
          have hsame : state' = state := hinc
          subst hsame
          have hcountedValue := (hentry.rel.read fvarId).trans hvalue
          have hstep : ∃ counted', Increment value count true false counted counted' := by
            have hpresentValue := hpresent.locals _ _ hcountedValue
            cases value with
            | tagged payload => exact ⟨counted, .taggedChecked payload count counted⟩
            | heap address => exact Increment.exists_of_heap_isSome hpresentValue count true
            | scalar => exact hpresentValue.elim
          obtain ⟨counted', hstep⟩ := hstep
          obtain ⟨resultC, hrun, hlifted⟩ := ih hnext' hjoins (hentry.increment hstep)
            (hpresent.increment hstep)
          exact ⟨resultC, .increment hcountedValue hstep hrun, hlifted.append⟩
  | decrement => cases hcode
  | delete => cases hcode

/-! ## The existence of the release

A release step frees an object or pops the worklist, so the number of present objects below
`next`, then the length of the worklist, decreases. `State.Covers` makes every popped object
present: an object of count 1 at the head of the worklist has no other owner, so freeing it
leaves every other entry, root and heap edge pointing to a present object. -/

/-- The number of present objects at addresses below `bound`. -/
def presentCountUpTo (heap : Heap) : Nat → Nat
  | 0 => 0
  | bound + 1 => presentCountUpTo heap bound + if (heap bound).isSome then 1 else 0

/-- Replacing a present object keeps the number of present objects. -/
theorem presentCountUpTo_insert {heap : Heap} {address : Address} (object : HeapObject)
    (hpresent : (heap address).isSome) :
    ∀ bound, presentCountUpTo (heap.insert address object) bound = presentCountUpTo heap bound
  | 0 => rfl
  | bound + 1 => by
      simp only [presentCountUpTo, presentCountUpTo_insert object hpresent bound]
      by_cases haddress : bound = address
      · subst haddress
        simp [hpresent]
      · rw [Heap.insert_other _ _ _ _ haddress]

/-- Erasing an object does not increase the number of present objects. -/
theorem presentCountUpTo_erase_le (heap : Heap) (address : Address) :
    ∀ bound, presentCountUpTo (heap.erase address) bound ≤ presentCountUpTo heap bound
  | 0 => Nat.le_refl 0
  | bound + 1 => by
      have hle := presentCountUpTo_erase_le heap address bound
      simp only [presentCountUpTo]
      by_cases haddress : bound = address
      · subst haddress
        simp only [Heap.erase_self, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        omega
      · rw [Heap.erase_other _ _ _ haddress]
        omega

/-- Erasing a present object below `bound` lowers the number of present objects below
`bound`. -/
theorem presentCountUpTo_erase_lt {heap : Heap} {address : Address}
    (hpresent : (heap address).isSome) :
    ∀ {bound}, address < bound →
      presentCountUpTo (heap.erase address) bound < presentCountUpTo heap bound
  | 0, hlt => (Nat.not_lt_zero _ hlt).elim
  | bound + 1, hlt => by
      simp only [presentCountUpTo]
      by_cases haddress : bound = address
      · subst haddress
        have hle := presentCountUpTo_erase_le heap bound bound
        simp only [Heap.erase_self, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          hpresent]
        omega
      · have hlt' : address < bound :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) (fun h => haddress h.symm)
        have hlower := presentCountUpTo_erase_lt hpresent hlt'
        rw [Heap.erase_other _ _ _ haddress]
        omega

/-- A synchronous child of an object below `next` is an incoming heap edge. -/
theorem heapOwnedCount_pos_of_mem {state : Runtime.State} {source target : Address}
    {object : HeapObject} {children : List Runtime.Value} (hbelow : state.HeapBelowNext)
    (hlookup : state.heap source = some object)
    (hchildren : object.payload.synchronousChildren? = some children)
    (hmem : Runtime.Value.heap target ∈ children) : 0 < state.heapOwnedCount target := by
  have hsplit := Heap.ownedCountUpTo_erase state.heap source state.next target
    (hbelow _ _ hlookup)
  have hcontribution : 0 < state.heap.ownedContribution source target := by
    simp only [Heap.ownedContribution, hlookup, HeapObject.synchronousOwnedCount, hchildren]
    exact ownedAddressCount_pos_of_mem hmem
  unfold State.heapOwnedCount
  omega

/-- A value present in a state is present in a state with at least the same objects. -/
theorem PresentValue.mono {state state' : Runtime.State} {value : Runtime.Value}
    (hheap : ∀ address, (state.heap address).isSome → (state'.heap address).isSome)
    (hpresent : PresentValue state value) : PresentValue state' value := by
  cases value with
  | tagged => trivial
  | scalar => exact hpresent.elim
  | heap address => exact hheap address hpresent

/-- A present value that does not point to `address` is present after erasing `address`. -/
theorem PresentValue.eraseObject {state : Runtime.State} {value : Runtime.Value}
    {address : Address} (hpresent : PresentValue state value)
    (hne : ∀ target, value = .heap target → target ≠ address) :
    PresentValue (state.eraseObject address) value := by
  cases value with
  | tagged => trivial
  | scalar => exact hpresent.elim
  | heap target =>
      change ((state.heap.erase address) target).isSome
      rw [Heap.erase_other _ _ _ (hne target rfl)]
      exact hpresent

/-- The synchronous release of `worklist` from `state` with owners `roots` outside it can
start and keep going: objects lie below `next`, `state` covers `roots` and `worklist`, every
object has synchronous children (it is not a task, promise or external object) that are tagged
values or present objects, and so is every worklist entry. -/
structure Releasable (state : Runtime.State) (roots worklist : List Runtime.Value) : Prop where
  below : state.HeapBelowNext
  covers : state.Covers roots worklist
  children : ∀ address object, state.heap address = some object →
    ∃ children, object.payload.synchronousChildren? = some children ∧
      ∀ value ∈ children, PresentValue state value
  worklist : ∀ value ∈ worklist, PresentValue state value

/-- One step that keeps the objects and the number of present objects keeps `Releasable` for
the rest of the worklist. -/
theorem Releasable.step_of_heap {state state' : Runtime.State} {roots rest : List Runtime.Value}
    {value : Runtime.Value} (hready : Releasable state roots (value :: rest))
    (hstep : SynchronousReleaseStep (value :: rest) state rest state')
    (herasure : state'.CountErasure state)
    (hheap : ∀ address, (state.heap address).isSome → (state'.heap address).isSome) :
    Releasable state' roots rest := by
  refine ⟨hstep.preserves_heapBelowNext hready.below,
    (SynchronousRelease.tail hstep (.refl _ _)).preserves_covers hready.below hready.covers,
    fun address object hlookup => ?_,
    fun value' hmem => (hready.worklist value' (List.mem_cons_of_mem _ hmem)).mono hheap⟩
  obtain ⟨references, hlookup'⟩ := herasure.objects address object hlookup
  obtain ⟨children, hchildren, hpresent⟩ := hready.children address _ hlookup'
  exact ⟨children, hchildren, fun value' hmem => (hpresent value' hmem).mono hheap⟩

/-- Every `Releasable` worklist is released to the empty worklist, and the released state is
`Releasable` for the same roots and the empty worklist. -/
theorem Releasable.exists_release {state : Runtime.State} {roots worklist : List Runtime.Value}
    (hready : Releasable state roots worklist) :
    ∃ released, SynchronousRelease worklist state [] released ∧ Releasable released roots [] := by
  suffices h : ∀ count (state : Runtime.State) (worklist : List Runtime.Value),
      presentCountUpTo state.heap state.next = count → Releasable state roots worklist →
        ∃ released, SynchronousRelease worklist state [] released ∧
          Releasable released roots [] from
    h _ state worklist rfl hready
  intro count
  refine Nat.strongRecOn count ?_
  intro count ihcount state worklist hcount hready
  induction worklist generalizing state with
  | nil => exact ⟨state, .refl _ _, hready⟩
  | cons value rest ihrest =>
    cases value with
    | tagged payload =>
        have hstep := SynchronousReleaseStep.tagged payload rest state
        obtain ⟨released, hrelease, hdone⟩ := ihrest state hcount
          (hready.step_of_heap hstep (.refl _) fun _ h => h)
        exact ⟨released, .tail hstep hrelease, hdone⟩
    | scalar => exact (hready.worklist _ List.mem_cons_self).elim
    | heap address =>
        have hpresent : (state.heap address).isSome := hready.worklist _ List.mem_cons_self
        obtain ⟨object, hlookup⟩ := Option.isSome_iff_exists.mp hpresent
        have hpos : ∀ references, object.header.references.count? = some references →
            0 < references := fun references hreferences => by
          have h := hready.covers address object references hlookup hreferences
          simp only [ownedAddressCount_cons, Value.ownedAddressCount_heap_self] at h
          omega
        rcases RefCount.eq_uncounted_or_final_or_decrementNonfinal _ hpos with
          huncounted | hfinal | ⟨references, hdecrement⟩
        · have hstep := SynchronousReleaseStep.uncounted (rest := rest) hlookup huncounted
          obtain ⟨released, hrelease, hdone⟩ := ihrest state hcount
            (hready.step_of_heap hstep (.refl _) fun _ h => h)
          exact ⟨released, .tail hstep hrelease, hdone⟩
        · obtain ⟨children, hchildren, hchildrenPresent⟩ :=
            hready.children address object hlookup
          have hstep := SynchronousReleaseStep.final (rest := rest) hlookup hfinal hchildren
          obtain ⟨-, hheap, hrest⟩ :=
            SynchronousReleaseStep.final_has_no_other_owners_of_covers roots rest state
              address object hready.covers hlookup hfinal
          have hnotChild : ∀ source object' children', state.heap source = some object' →
              object'.payload.synchronousChildren? = some children' →
                ∀ target, Runtime.Value.heap target ∈ children' → target ≠ address := by
            rintro source object' children' hlookup' hchildren' target hmem rfl
            have := heapOwnedCount_pos_of_mem hready.below hlookup' hchildren' hmem
            omega
          have hready' : Releasable (state.eraseObject address) roots (children ++ rest) := by
            refine ⟨hstep.preserves_heapBelowNext hready.below,
              (SynchronousRelease.tail hstep (.refl _ _)).preserves_covers hready.below
                hready.covers, fun source object' hlookup' => ?_, fun value hmem => ?_⟩
            · have hsource : source ≠ address := by
                rintro rfl
                simp [State.eraseObject, Heap.erase_self] at hlookup'
              have hlookup'' : state.heap source = some object' := by
                simpa [State.eraseObject, Heap.erase_other _ _ _ hsource] using hlookup'
              obtain ⟨children', hchildren', hpresent'⟩ :=
                hready.children source object' hlookup''
              exact ⟨children', hchildren', fun value hmem => (hpresent' value hmem).eraseObject
                (fun target htarget => hnotChild source object' children' hlookup''
                  hchildren' target (htarget ▸ hmem))⟩
            · rcases List.mem_append.mp hmem with hmem | hmem
              · exact (hchildrenPresent value hmem).eraseObject (fun target htarget =>
                  hnotChild address object children hlookup hchildren target (htarget ▸ hmem))
              · refine (hready.worklist value (List.mem_cons_of_mem _ hmem)).eraseObject ?_
                rintro target rfl rfl
                have := ownedAddressCount_pos_of_mem hmem
                omega
          have hlower : presentCountUpTo (state.eraseObject address).heap
              (state.eraseObject address).next < count :=
            hcount ▸ presentCountUpTo_erase_lt hpresent (hready.below _ _ hlookup)
          obtain ⟨released, hrelease, hdone⟩ :=
            ihcount _ hlower (state.eraseObject address) (children ++ rest) rfl hready'
          exact ⟨released, .tail hstep hrelease, hdone⟩
        · have hstep := SynchronousReleaseStep.nonfinal (rest := rest) hlookup hdecrement
          have hheap : ∀ target, (state.heap target).isSome →
              ((state.replaceObject address (object.withReferences references)).heap
                target).isSome := by
            intro target htarget
            by_cases haddress : target = address
            · subst haddress
              simp [State.replaceObject]
            · simpa [State.replaceObject, Heap.insert_other _ _ _ _ haddress] using htarget
          have hcount' : presentCountUpTo
              (state.replaceObject address (object.withReferences references)).heap
              (state.replaceObject address (object.withReferences references)).next =
                count :=
            (presentCountUpTo_insert _ hpresent _).trans hcount
          obtain ⟨released, hrelease, hdone⟩ := ihrest _ hcount'
            (hready.step_of_heap hstep (.replaceReferences hlookup _) hheap)
          exact ⟨released, .tail hstep hrelease, hdone⟩

/-- In a heap whose objects have present synchronous children, the first token of an `Entry`,
when it is an object, or a tagged value under a checked `dec`, has a counted `dec` by one with no
known object count, and the state after it is `Releasable` for the remaining tokens and the empty
worklist. -/
theorem Entry.exists_decrement {value : Runtime.Value} {tokens : List Runtime.Value}
    {logical counted : Runtime.State} {check : Bool}
    (hentry : Entry (value :: tokens) logical counted)
    (hchildren : ∀ address object, counted.heap address = some object →
      ∃ children, object.payload.synchronousChildren? = some children ∧
        ∀ value ∈ children, PresentValue counted value)
    (hvalue : value.IsObject) (hcheck : ∀ payload, value = .tagged payload → check) :
    ∃ counted', ReferenceDecrement value 1 check false none counted counted' ∧
      Releasable counted' tokens [] := by
  cases value with
  | tagged payload =>
      obtain rfl : check = true := hcheck payload rfl
      refine ⟨counted, .taggedChecked payload 1 rfl counted, hentry.below,
        fun address object references hlookup hreferences => ?_, hchildren,
        fun _ hmem => by cases hmem⟩
      have h := hentry.covers address object references hlookup hreferences
      simp only [ownedAddressCount_cons, ownedAddressCount_nil] at h ⊢
      omega
  | scalar => exact hvalue.elim
  | heap address =>
      have hready : Releasable counted tokens [.heap address] := by
        refine ⟨hentry.below, fun address' object references hlookup hreferences => ?_,
          hchildren, fun value hmem => ?_⟩
        · have h := hentry.covers address' object references hlookup hreferences
          simp only [ownedAddressCount_cons, ownedAddressCount_nil] at h ⊢
          omega
        · rw [List.mem_singleton.mp hmem]
          exact hentry.live address List.mem_cons_self
      obtain ⟨released, hrelease, hdone⟩ := hready.exists_release
      exact ⟨released, .genericHeap rfl hrelease, hdone⟩


/-! ## `dec` at the end of a run

`Final pending code` is a run of `dec x 1 c` steps, not persistent and with no known object count,
that ends in `return` or `unreachable`; the `dec`s release the variables of `pending` in order. Its
counted run frees objects, so it needs that the released variables hold tokens. -/

/-- `ownedAddressCount` does not depend on the order of the values. -/
theorem _root_.LeanCodegen.Runtime.ownedAddressCount_perm {address : Address}
    {values values' : List Runtime.Value} (hperm : values.Perm values') :
    ownedAddressCount address values = ownedAddressCount address values' := by
  induction hperm with
  | nil => rfl
  | cons value _ ih => simp only [ownedAddressCount_cons, ih]
  | swap value value' values =>
      simp only [ownedAddressCount_cons]
      omega
  | trans _ _ ih ih' => exact ih.trans ih'

/-- `Entry` does not depend on the order of the tokens. -/
theorem Entry.perm {tokens tokens' : List Runtime.Value} {logical counted : Runtime.State}
    (hentry : Entry tokens logical counted) (hperm : tokens.Perm tokens') :
    Entry tokens' logical counted :=
  ⟨hentry.rel, hentry.below, fun address object references hlookup hreferences => by
      rw [← ownedAddressCount_perm hperm]
      exact hentry.covers address object references hlookup hreferences,
    fun address hmem => hentry.live address (hperm.mem_iff.mpr hmem)⟩

/-- `Final pending code`: `code` is `dec x₁ 1 c₁; …; dec xₙ 1 cₙ` followed by `return` or
`unreachable`, with each `dec` not persistent and with no known object count, where
`x₁, …, xₙ` are the first `n` variables of `pending`, in order. -/
inductive Final : List FVarId → Code .impure → Prop where
  | return (pending : List FVarId) (fvarId : FVarId) : Final pending (.return fvarId)
  | unreach (pending : List FVarId) (type : Expr) : Final pending (.unreach type)
  | decrement {pending : List FVarId} {fvarId : FVarId} {check : Bool} {next : Code .impure}
      (hnext : Final pending next) : Final (fvarId :: pending) (.dec fvarId 1 check false none next)

/-- For `Final` code: every logical run under `ghostRC (model primitives)` of `Final pending
code` lifts to a counted run under `Runtime.model primitives'` with the concrete `dec` that
returns the same value (or reaches `unreachable`), when every variable of `pending` holds an
object in the logical state, the values of `pending` and `rest` are the tokens up to order, and
every counted object has synchronous children that are tagged values or present objects. Each
`dec` releases its object through `SynchronousRelease`, which may free it and its descendants.
`Entry` holds at the end for the values of `pending` that are left, in front of `rest`. -/
theorem Entry.lift_final {primitives primitives' : Primitives} {joins : JoinEnv}
    {pending : List FVarId} {code : Code .impure} {logical : Runtime.State}
    {result : ExecResult (ghostRC (model primitives))}
    (hfinal : Final pending code)
    (hexec : Exec (ghostRC (model primitives)) joins logical code result)
    {tokens rest : List Runtime.Value} {counted : Runtime.State}
    (hentry : Entry tokens logical counted)
    (hpending : ∀ fvarId ∈ pending, ∃ address, logical.read fvarId = some (.heap address))
    (hperm : (pending.filterMap logical.read ++ rest).Perm tokens)
    (hchildren : ∀ address object, counted.heap address = some object →
      ∃ children, object.payload.synchronousChildren? = some children ∧
        ∀ value ∈ children, PresentValue counted value) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted code resultC ∧
      Lifted rest result resultC := by
  induction hfinal generalizing tokens counted with
  | «return» pending fvarId =>
      obtain ⟨value, -, rfl, hrun⟩ :=
        hentry.exec_return (primitives' := primitives'.withConcreteReferenceEffects) hexec
      exact ⟨_, hrun, rfl, _, hentry.perm hperm.symm⟩
  | unreach pending type =>
      rw [(Exec.unreachable_iff _ _ _ _ _).mp hexec]
      exact ⟨_, .unreachable, _, hentry.perm hperm.symm⟩
  | @decrement pending fvarId check next hnext ih =>
      obtain ⟨address, hread⟩ := hpending fvarId List.mem_cons_self
      have hperm' : (Runtime.Value.heap address :: (pending.filterMap logical.read ++ rest)).Perm
          tokens := by
        simpa [List.filterMap_cons, hread] using hperm
      have hentry' := hentry.perm hperm'.symm
      obtain ⟨counted', hdecrement, hready⟩ :=
        hentry'.exists_decrement (check := check) hchildren trivial (fun _ h => by cases h)
      obtain ⟨hentry'', hnext', hlift⟩ :=
        hentry'.exec_decrement (primitives' := primitives') hexec hread hdecrement
      obtain ⟨resultC, hrun, hlifted⟩ := ih (hexec := hnext') (hentry := hentry'')
        (hpending := fun fvarId' hmem => hpending fvarId' (List.mem_cons_of_mem _ hmem))
        (hperm := .refl _) (hchildren := hready.children)
      exact ⟨resultC, hlift resultC hrun, hlifted⟩

/-! ## Fragment code that ends in `dec`

`FragmentFinal pending code` is fragment code whose `return` and `unreachable` may follow `dec`s
of the variables of `pending`, in order. The prefix in `Fragment` frees nothing and keeps the
values of `pending`; its checked `inc`s add tokens to `rest`. -/

/-- Every object of `state` has synchronous children (it is not a task, promise or external
object), and they are tagged values or objects present in `state`. -/
def ChildrenPresent (state : Runtime.State) : Prop :=
  ∀ address object, state.heap address = some object →
    ∃ children, object.payload.synchronousChildren? = some children ∧
      ∀ value ∈ children, PresentValue state value

/-- A counted `inc` keeps `ChildrenPresent`. -/
theorem ChildrenPresent.increment {state state' : Runtime.State} {value : Runtime.Value}
    {count : Nat} {check persistent : Bool} (hchildren : ChildrenPresent state)
    (hincrement : Increment value count check persistent state state') :
    ChildrenPresent state' := by
  intro address object hlookup
  obtain ⟨references, hlookup'⟩ := hincrement.countErasure.objects address object hlookup
  obtain ⟨children, hsynchronous, hpresent⟩ := hchildren address _ hlookup'
  exact ⟨children, hsynchronous, fun value' hmem => (hpresent value' hmem).increment hincrement⟩

/-- Writing a local keeps `ChildrenPresent`. -/
theorem ChildrenPresent.write {state : Runtime.State} (hchildren : ChildrenPresent state)
    (fvarId : FVarId) (value : Runtime.Value) : ChildrenPresent (state.write fvarId value) :=
  hchildren

/-- Binding parameters keeps `ChildrenPresent`. -/
theorem ChildrenPresent.bindParams {primitives : Primitives} :
    ∀ {parameters : List (Param .impure)} {values : List Runtime.Value}
      {state bound : Runtime.State},
      ChildrenPresent state →
        LeanCodegen.bindParams (model primitives) parameters values state = some bound →
          ChildrenPresent bound
  | [], [], _, _, hchildren, binding => by
      cases Option.some.inj binding
      exact hchildren
  | [], _ :: _, _, _, _, binding => by simp [LeanCodegen.bindParams] at binding
  | _ :: _, [], _, _, _, binding => by simp [LeanCodegen.bindParams] at binding
  | parameter :: _, value :: _, _, _, hchildren, binding => by
      simp only [LeanCodegen.bindParams] at binding
      exact ChildrenPresent.bindParams (hchildren.write parameter.fvarId value) binding

/-- `Lifted` does not depend on the order of the tokens. -/
theorem Lifted.perm {primitives primitives' : Primitives} {tokens tokens' : List Runtime.Value}
    {result : ExecResult (ghostRC (model primitives))} {resultC : ExecResult (model primitives')}
    (hlifted : Lifted tokens result resultC) (hperm : tokens.Perm tokens') :
    Lifted tokens' result resultC := by
  match result, resultC, hlifted with
  | .returned _ _, .returned _ _, ⟨hvalue, added, hentry⟩ =>
      exact ⟨hvalue, added, hentry.perm (hperm.append_left added)⟩
  | .unreachable _, .unreachable _, ⟨added, hentry⟩ =>
      exact ⟨added, hentry.perm (hperm.append_left added)⟩

/-- Writing a local whose name is not that of any variable of `pending` keeps the values of
`pending`. -/
theorem filterMap_read_write {state : Runtime.State} {fvarId : FVarId} {value : Runtime.Value} :
    ∀ {pending : List FVarId}, (∀ fvarId' ∈ pending, fvarId'.name ≠ fvarId.name) →
      pending.filterMap (state.write fvarId value).read = pending.filterMap state.read
  | [], _ => rfl
  | fvarId' :: pending, hfresh => by
      have hread : (state.write fvarId value).read fvarId' = state.read fvarId' := by
        simp [State.read, State.write, hfresh fvarId' List.mem_cons_self]
      simp only [List.filterMap_cons, hread,
        filterMap_read_write (fun fvarId'' hmem => hfresh fvarId'' (List.mem_cons_of_mem _ hmem))]

/-- `FragmentFinal pending code`: `code` is in `Fragment` except that each `return` and
`unreachable` may follow `dec`s of the first variables of `pending`, in order (`Final`); no
`let` of the prefix writes a variable with the name of a variable of `pending`; the bodies of
join points are `FragmentFinal []`. -/
inductive FragmentFinal : List FVarId → Code .impure → Prop where
  | final {pending : List FVarId} {code : Code .impure} (hfinal : Final pending code) :
      FragmentFinal pending code
  | objectProjection {pending : List FVarId} {decl : LetDecl .impure} {index : Nat}
      {object : FVarId} {next : Code .impure} (hdecl : decl.value = .oproj index object)
      (hfresh : ∀ fvarId ∈ pending, fvarId.name ≠ decl.fvarId.name)
      (hnext : FragmentFinal pending next) : FragmentFinal pending (.let decl next)
  | joinPoint {pending : List FVarId} {decl : FunDecl .impure} {next : Code .impure}
      (hvalue : FragmentFinal [] decl.value) (hnext : FragmentFinal pending next) :
      FragmentFinal pending (.jp decl next)
  | jump (pending : List FVarId) (fvarId : FVarId) (args : Array (Arg .impure)) :
      FragmentFinal pending (.jmp fvarId args)
  | cases {pending : List FVarId} {cases : Cases .impure}
      (halts : ∀ alt ∈ cases.alts.toList, FragmentFinal pending alt.getCode) :
      FragmentFinal pending (.cases cases)
  | increment {pending : List FVarId} {fvarId : FVarId} {count : Nat} {next : Code .impure}
      (hnext : FragmentFinal pending next) :
      FragmentFinal pending (.inc fvarId count true false next)

/-- For `FragmentFinal` code: every logical run under `ghostRC (model primitives)` of
`FragmentFinal pending code`, with the bodies of all join points `FragmentFinal []`, lifts to a
counted run under `Runtime.model primitives'` with the concrete `dec` that returns the same value
(or reaches `unreachable`), when the counted state is `Present` and `ChildrenPresent`, every
variable of `pending` holds an object in the logical state, and the values of `pending` and
`rest` are the tokens up to order. The `inc`s add tokens; the `dec`s of `Final` release them
through `SynchronousRelease`. `Entry` holds at the end for some tokens in front of `rest`. -/
theorem Entry.lift_fragmentFinal {primitives primitives' : Primitives} {joins : JoinEnv}
    {logical : (ghostRC (model primitives)).State} {code : Code .impure}
    {result : ExecResult (ghostRC (model primitives))}
    (hexec : Exec (ghostRC (model primitives)) joins logical code result)
    {pending : List FVarId} (hcode : FragmentFinal pending code)
    (hjoins : ∀ fvarId decl, joins fvarId = some decl → FragmentFinal [] decl.value)
    {tokens rest : List Runtime.Value} {counted : Runtime.State}
    (hentry : Entry tokens logical counted) (hpresent : Present counted)
    (hpending : ∀ fvarId ∈ pending, ∃ address, logical.read fvarId = some (.heap address))
    (hperm : (pending.filterMap logical.read ++ rest).Perm tokens)
    (hchildren : ChildrenPresent counted) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted code resultC ∧
      Lifted rest result resultC := by
  induction hexec generalizing pending tokens rest counted with
  | @letStep state state' value joins next result decl hvalue hnext ih =>
      cases hcode with
      | final hfinal => cases hfinal
      | objectProjection hdecl hfresh hnext' =>
          rw [hdecl] at hvalue
          obtain ⟨objectValue, hobject, hprojection⟩ :=
            (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp hvalue
          have hcountedObject := (hentry.rel.read _).trans hobject
          obtain ⟨hcounted, rfl⟩ := hentry.rel.objectProjection hprojection
            (fun address h => by
              have := hpresent.locals _ _ hcountedObject
              rw [h] at this
              exact this)
          obtain ⟨resultC, hrun, hlifted⟩ := ih (hcode := hnext') (hjoins := hjoins)
            (hentry := hentry.write decl.fvarId value)
            (hpresent := hpresent.write decl.fvarId (hpresent.objectProjection hcounted))
            (hpending := fun fvarId hmem => by
              obtain ⟨address, hread⟩ := hpending fvarId hmem
              refine ⟨address, ?_⟩
              change (State.write _ decl.fvarId value).read fvarId = _
              simpa [State.read, State.write, hfresh fvarId hmem] using hread)
            (hperm := (congrArg (fun values => (values ++ rest).Perm tokens)
              (filterMap_read_write (state := state') (value := value) hfresh)).mpr hperm)
            (hchildren := hchildren.write decl.fvarId value)
          refine ⟨resultC, .letStep ?_ hrun, hlifted⟩
          rw [hdecl]
          exact (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mpr ⟨objectValue, hcountedObject,
            hcounted⟩
  | joinPoint hnext ih =>
      cases hcode with
      | final hfinal => cases hfinal
      | joinPoint hvalue hnext' =>
          obtain ⟨resultC, hrun, hlifted⟩ := ih (hcode := hnext') (hjoins := fun fvarId decl'
            hjoin => by
              simp only [JoinEnv.insert] at hjoin
              split at hjoin
              · cases hjoin
                exact hvalue
              · exact hjoins fvarId decl' hjoin)
            (hentry := hentry) (hpresent := hpresent) (hpending := hpending) (hperm := hperm)
            (hchildren := hchildren)
          exact ⟨resultC, .joinPoint hrun, hlifted⟩
  | jump hjoin hargs hbind hbody ih =>
      obtain ⟨counted', hbind', hentry'⟩ :=
        Entry.bindParams (primitives' := primitives'.withConcreteReferenceEffects) hentry hbind
      have hargs' := hentry.rel.evalArgs (primitives' := primitives'.withConcreteReferenceEffects)
        hargs
      obtain ⟨resultC, hrun, hlifted⟩ := ih (pending := []) (rest := tokens)
        (hcode := hjoins _ _ hjoin) (hjoins := hjoins) (hentry := hentry')
        (hpresent := hpresent.bindParams (hpresent.evalArgs hargs') hbind')
        (hpending := fun _ hmem => by cases hmem) (hperm := .refl _)
        (hchildren := hchildren.bindParams hbind')
      exact ⟨resultC, .jump hjoin hargs' hbind' hrun, (hlifted.perm hperm.symm).append⟩
  | cases hdiscr htag hselect hbody ih =>
      cases hcode with
      | final hfinal => cases hfinal
      | cases halts =>
          obtain ⟨alt, hmem, rfl⟩ := selectAlt?_mem hselect
          have hcountedDiscr := (hentry.rel.read _).trans hdiscr
          have htag' := (hentry.rel.caseTag?_eq (fun address h => by
            have := hpresent.locals _ _ hcountedDiscr
            rw [h] at this
            exact this)).trans htag
          obtain ⟨resultC, hrun, hlifted⟩ := ih (hcode := halts alt hmem) (hjoins := hjoins)
            (hentry := hentry) (hpresent := hpresent) (hpending := hpending) (hperm := hperm)
            (hchildren := hchildren)
          exact ⟨resultC, .cases hcountedDiscr htag' hselect hrun, hlifted⟩
  | «return» hvalue =>
      cases hcode with
      | final hfinal =>
          exact Entry.lift_final hfinal (.return hvalue) hentry hpending hperm hchildren
  | unreachable =>
      cases hcode with
      | final hfinal =>
          exact Entry.lift_final hfinal .unreachable hentry hpending hperm hchildren
  | objectSet => cases hcode with | final hfinal => cases hfinal
  | usizeSet => cases hcode with | final hfinal => cases hfinal
  | scalarSet => cases hcode with | final hfinal => cases hfinal
  | setTag => cases hcode with | final hfinal => cases hfinal
  | @increment state fvarId value count check persistent state' joins next result hvalue hinc
      hnext ih =>
      cases hcode with
      | final hfinal => cases hfinal
      | increment hnext' =>
          have hsame : state' = state := hinc
          subst hsame
          have hcountedValue := (hentry.rel.read fvarId).trans hvalue
          have hstep : ∃ counted', Increment value count true false counted counted' := by
            have hpresentValue := hpresent.locals _ _ hcountedValue
            cases value with
            | tagged payload => exact ⟨counted, .taggedChecked payload count counted⟩
            | heap address => exact Increment.exists_of_heap_isSome hpresentValue count true
            | scalar => exact hpresentValue.elim
          obtain ⟨counted', hstep⟩ := hstep
          obtain ⟨resultC, hrun, hlifted⟩ := ih
            (rest := (List.replicate count value : List Runtime.Value) ++ rest) (hcode := hnext')
            (hjoins := hjoins) (hentry := hentry.increment hstep)
            (hpresent := hpresent.increment hstep) (hpending := hpending)
            (hperm := (List.perm_append_comm_assoc _ _ _).trans (hperm.append_left _))
            (hchildren := hchildren.increment hstep)
          exact ⟨resultC, .increment hcountedValue hstep hrun, hlifted.append⟩
  | decrement hvalue hdec hnext =>
      cases hcode with
      | final hfinal =>
          exact Entry.lift_final hfinal (.decrement hvalue hdec hnext) hentry hpending hperm
            hchildren
  | delete => cases hcode with | final hfinal => cases hfinal

/-- `Entry.lift_fragmentFinal` at the closed model of a module `P`: the counted run is under
`Runtime.model ((primitives'.withConcreteReferenceEffects).closeCalls P)`, whose calls of the
declarations of `P` run their bodies with the concrete `dec`. -/
theorem Entry.lift_fragmentFinal_closeCalls {primitives primitives' : Primitives}
    (P : List (Decl .impure)) {joins : JoinEnv} {logical : (ghostRC (model primitives)).State}
    {code : Code .impure} {result : ExecResult (ghostRC (model primitives))}
    (hexec : Exec (ghostRC (model primitives)) joins logical code result)
    {pending : List FVarId} (hcode : FragmentFinal pending code)
    (hjoins : ∀ fvarId decl, joins fvarId = some decl → FragmentFinal [] decl.value)
    {tokens rest : List Runtime.Value} {counted : Runtime.State}
    (hentry : Entry tokens logical counted) (hpresent : Present counted)
    (hpending : ∀ fvarId ∈ pending, ∃ address, logical.read fvarId = some (.heap address))
    (hperm : (pending.filterMap logical.read ++ rest).Perm tokens)
    (hchildren : ChildrenPresent counted) :
    ∃ resultC, Exec (model ((primitives'.withConcreteReferenceEffects).closeCalls P)) joins
        counted code resultC ∧
      Lifted rest result resultC :=
  Entry.lift_fragmentFinal (primitives' := (primitives'.withConcreteReferenceEffects).closeCalls P)
    hexec hcode hjoins hentry hpresent hpending hperm hchildren

end LeanCodegen.Source.Ownership.Invariant
