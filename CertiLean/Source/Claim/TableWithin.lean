/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Claim.TableHeap
public import CertiLean.Source.Ownership.Within

/-!
# The standard externs stay in what their arguments reach

A step of a standard extern stores and returns only values that its arguments reach, fresh objects
and scalars, and builds no closure (`Stays`):

* `Prim.stays`: every step of the externs of the source model;
* `ArrayOp.CountedStep.stays`, `NatCallOp.Step.stays`, `ExactOp.Step.stays`, `RuntimeTable.stays`,
  `ForeignCall.StepWith.stays`: every step of every table, whatever the foreign calls answer;
* `CallFamily.stays`, `Source.Model.routePrims_stays`: every call of the tables beside other threads, and of the
  source primitives of the counted route. Other threads store values of their own. So such a call stays in what its
  arguments and these values reach (`ForeignAnswers.Stores`).

All results hold for every state. Proof scope: none by itself.
-/

@[expose] public section

namespace CertiLean.Source.Model

open Lean CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract (CopyRule StringCopyRule)

variable {values : List Value} {state later : State} {result : Value}

/-! ## The externs of the source model -/

/-- The built result of an `Int` operation stays: it is a small integer or a new big number. -/
theorem IntResult.stays {number : Int} (values : List Value)
    (built : IntResult state number later result) : Stays values state later result := by
  rcases built with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · exact fun _ _ within _ => ⟨within, trivial⟩
  · exact .leaf _ rfl nofun

/-- An increment of an argument, which is the result, stays. -/
theorem stays_retained {value : Value} (member : value ∈ values)
    (step : Increment value 1 true false state later) : Stays values state later value :=
  fun _ _ within held => ⟨within.increment step, held _ member⟩

/-- A step that keeps the state and returns a scalar or a tagged value stays. -/
theorem stays_same (values : List Value) (state : State)
    (plain : ∀ S : Address → Prop, result.In S) : Stays values state state result :=
  fun S _ within _ => ⟨within, plain S⟩

/-- **Every step of an extern of the source model stays in what its arguments reach.** -/
theorem Prim.stays {function : Name} (step : Prim function values state later result) :
    Stays values state later result := by
  induction step with
  | natAdd _ _ built | natSub _ _ built | natMul _ _ built | natDiv _ _ built | natLand _ _ built
  | natLor _ _ built | natXor _ _ built | natShiftRight _ _ _ built => exact built.stays _
  | natDecEq | natDecLt | natDecLe | intDecEq | intDecLt | intDecLe | usizeToNat | uint64ToNat
  | uintToNat | uintOfNat | intOfInt | uintOfBitVec | objTagNat =>
      exact stays_same _ _ fun _ => trivial
  | intOfNat _ built =>
      rcases built with ⟨-, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
      · exact fun _ _ within held => ⟨within, held _ List.mem_cons_self⟩
      · exact .leaf _ rfl nofun
  | intArith _ _ built =>
      unfold IntOp.Result at built
      split at built
      · next retained =>
          obtain ⟨rfl, step⟩ := built
          obtain ⟨-, rfl⟩ := IntOp.retained?_some retained
          exact stays_retained List.mem_cons_self step
      · exact built.stays _
  | row call =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := rowCall?_eq_some call
      exact stays_same _ _ fun _ => trivial
  | cAlias _ _ _ stays => exact stays
  | natMod _ _ built =>
      unfold NatModResult at built
      split at built
      · next address retained =>
          obtain ⟨rfl, step⟩ := built
          unfold natModRetained? at retained
          split at retained
          · cases retained
            exact stays_retained List.mem_cons_self step
          · cases retained
      · exact built.stays _
  | intNatAbs _ kept built =>
      intro S N within held
      refine built.stays _ (?_ : State.Within S N _) held
      unfold NatAbsKept at kept
      split at kept
      · split at kept
        · obtain ⟨_, increment, drop⟩ := kept
          exact (within.increment increment).decrementNonfinal drop
        · exact kept ▸ within
      · exact kept ▸ within

/-! ## The `Array` table -/

/-- **Every step of an operation of the `Array` table stays**: it returns a scalar, an element or
the array itself, and stores only its arguments and elements. -/
theorem ArrayOp.Step.stays {op : ArrayOp} (step : op.Step values state later result) :
    Stays values state later result := by
  intro S N within held
  have elementsOf {address : Address} {object : HeapObject} {size capacity : Nat}
      {elements : List Value} (member : .heap address ∈ values)
      (lookup : state.heap address = some object)
      (array : object.payload = .array size capacity elements) :
      ∀ value ∈ elements, value.In S := by
    have object := within.objects (held _ member) lookup
    rw [array] at object
    exact object.values
  have write {address : Address} {object : HeapObject} {size capacity : Nat}
      {elements : List Value} (stored : ∀ value ∈ elements, value.In S) :
      (state.replaceObject address { object with payload := .array size capacity elements }).Within
        S N :=
    within.replace fun _ => .array stored
  cases op with
  | mkEmpty | emptyWithCapacity =>
      obtain ⟨_, _, _, _, allocated⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj allocated
      exact within.allocate (.leaf rfl nofun)
  | replicate =>
      obtain ⟨_, count, value, _, rfl, _, _, _, allocated, increment⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj allocated
      have built := within.allocate (object := arrayObject count (List.replicate count value))
        (.array fun _ member => List.eq_of_mem_replicate member ▸ held value (by simp))
      exact ⟨built.1.increment increment, built.2⟩
  | extract | rawExtract | internalExtract =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, allocated⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj allocated
      exact within.allocate (.leaf rfl nofun)
  | push =>
      obtain ⟨_, address, _, value, _, _, _, rfl, lookup, _, array, _, _, rfl, rfl⟩ := step
      refine ⟨write fun other member => ?_, held _ (by simp)⟩
      rcases List.mem_append.mp member with member | member
      · exact elementsOf (by simp) lookup array _ member
      · exact List.mem_singleton.mp member ▸ held value (by simp)
  | set | uset =>
      obtain ⟨_, address, _, _, value, _, _, _, _, _, rfl, lookup, _, array, _, _, _, rfl, rfl⟩ :=
        step
      exact ⟨write (.set (elementsOf (by simp) lookup array) (held value (by simp))),
        held _ (by simp)⟩
  | pop =>
      obtain ⟨_, address, _, _, _, _, rfl, lookup, _, array, _, rfl, rfl⟩ := step
      exact ⟨write fun _ member =>
        elementsOf (by simp) lookup array _ (List.dropLast_subset _ member), held _ (by simp)⟩
  | swap =>
      obtain ⟨_, address, _, _, _, _, _, _, _, _, _, _, rfl, lookup, _, array, first, second, rfl,
        rfl⟩ := step
      have elements := elementsOf (by simp) lookup array
      exact ⟨write (.set (.set elements (elements _ (List.mem_of_getElem? second)))
        (elements _ (List.mem_of_getElem? first))), held _ (by simp)⟩
  | swapIfInBounds =>
      obtain ⟨_, address, _, _, _, _, _, _, rfl, lookup, array, rfl,
        ⟨_, _, _, first, second, rfl⟩ | ⟨_, rfl⟩⟩ := step
      · have elements := elementsOf (by simp) lookup array
        exact ⟨write (.set (.set elements (elements _ (List.mem_of_getElem? second)))
          (elements _ (List.mem_of_getElem? first))), held _ (by simp)⟩
      · exact ⟨within, held _ (by simp)⟩
  | getInternal | uget | getBang =>
      obtain ⟨_, _, _, _, _, _, _, _, rfl, lookup, array, _, element, _, increment⟩ := step
      exact ⟨within.increment increment,
        elementsOf (by simp) lookup array _ (List.mem_of_getElem? element)⟩
  | thunkGet =>
      obtain ⟨_, _, _, _, rfl, lookup, thunk, _, increment⟩ := step
      have object := within.objects (held _ (List.mem_cons_of_mem _ List.mem_cons_self)) lookup
      rw [thunk] at object
      exact ⟨within.increment increment, object.values _ (by simp [Payload.values])⟩
  | getBorrowed | ugetBorrowed | getBangBorrowed =>
      obtain ⟨_, _, _, _, _, _, _, _, rfl, lookup, array, _, element, _, rfl⟩ := step
      exact ⟨within, elementsOf (by simp) lookup array _ (List.mem_of_getElem? element)⟩
  | size | usize | utf8ByteSize =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
      exact ⟨within, trivial⟩
  | decEq =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
      exact ⟨within, trivial⟩
  | utf8Get | utf8Next | utf8Prev | internalGet | internalNext =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
      exact ⟨within, trivial⟩
  | utf8Byte | decodeChar | internalByte =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
      exact ⟨within, trivial⟩
  | posNext =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
      exact ⟨within, trivial⟩
  | atEnd | internalAtEnd =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
      exact ⟨within, trivial⟩
  | length | internalLength =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
      exact ⟨within, trivial⟩
  | rawNextFast | rawGetFast =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
      exact ⟨within, trivial⟩
  | memcmp | memcmpLt | memcmpCompare =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, rfl, rfl⟩ := step
      exact ⟨within, trivial⟩

/-- The copy of an array in `S` stays within `S` and `N`, and its address is in `S`. -/
theorem CopiesArray.within {rule : CopyRule}
    {address copy : Address} {S : Address → Prop} {N : Name → Prop}
    (copies : CopiesArray rule address state later copy) (within : state.Within S N)
    (held : S address) : later.Within S N ∧ S copy := by
  obtain ⟨_, _, elements, _, lookup, array, -, -, takes, allocated⟩ := copies
  have object := within.objects held lookup
  rw [array] at object
  obtain ⟨rfl, same⟩ := Prod.mk.inj allocated
  obtain rfl := Value.heap.inj same
  refine State.Within.allocate ?_ (.array object.values)
  cases takes with
  | moved => exact within.erase _
  | shared _ _ increments drop => exact (within.increments increments).decrementNonfinal drop

/-- **Every write of an array in place stays**: it stores an argument and gives up an element. -/
theorem ArrayOp.WriteStep.stays {op : ArrayOp} (write : op.WriteStep values state later result) :
    Stays values state later result := by
  intro S N within held
  have stored {address : Address} {index : Nat} {value : Value} (member : .heap address ∈ values)
      (new : value ∈ values) (stores : StoresElement address index value state later) :
      later.Within S N := by
    obtain ⟨_, _, _, _, _, _, lookup, -, array, -, -, -, release, -, rfl⟩ := stores
    have object := within.objects (held _ member) lookup
    rw [array] at object
    exact (within.release release).replace fun _ => .array (.set object.values (held _ new))
  unfold ArrayOp.WriteStep at write
  split at write
  · obtain ⟨_, _, _, _, _, rfl, stores, rfl⟩ := write
    exact ⟨stored (by simp) (by simp) stores, held _ (by simp)⟩
  · obtain ⟨_, _, _, _, _, rfl, stores, rfl⟩ := write
    exact ⟨stored (by simp) (by simp) stores, held _ (by simp)⟩
  · obtain ⟨_, _, rfl, ⟨_, _, _, _, lookup, -, array, release⟩, rfl⟩ := write
    have object := within.objects (held _ (List.mem_cons_of_mem _ List.mem_cons_self)) lookup
    rw [array] at object
    exact ⟨(within.replace fun _ => .array fun _ member =>
      object.values _ (List.dropLast_subset _ member)).release release, held _ (by simp)⟩
  · refine ArrayOp.Step.stays write within fun value member => ?_
    rcases List.mem_append.mp member with member | member
    · exact held _ member
    · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at member
      exact member ▸ trivial
  · exact ArrayOp.Step.stays write within held

/-- **Every step of an operation of the `Array` table on arrays with any number of references
stays.** -/
theorem ArrayOp.CountedStep.stays {op : ArrayOp}
    (step : op.CountedStep values state later result) : Stays values state later result := by
  rcases step.cases with step | ⟨_, -, write | ⟨_, _, _, _, _, rfl, copies, write⟩⟩
  · exact ArrayOp.Step.stays step
  · exact write.stays
  · intro S N within held
    have copied := copies.within within (held _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine write.stays copied.1 fun value member => ?_
    rcases List.mem_cons.mp member with rfl | member
    · exact held _ List.mem_cons_self
    · rcases List.mem_cons.mp member with rfl | member
      · exact copied.2
      · exact held _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))

/-! ## The other tables -/

/-- Every step of an exported `Nat` function stays. -/
theorem NatCallOp.Step.stays {op : NatCallOp} (step : op.Step values state later result) :
    Stays values state later result :=
  have ⟨_, _, _, evaluation⟩ := step
  evaluation.stays _

/-- Every step of an exact quotient stays. -/
theorem ExactOp.Step.stays {op : ExactOp} (step : op.Step values state later result) :
    Stays values state later result := by
  cases op with
  | nat =>
      obtain ⟨_, _, _, _, _, -, -, -, -, evaluation⟩ := step
      exact evaluation.stays _
  | int =>
      obtain ⟨_, _, _, _, _, -, -, -, -, built⟩ := step
      exact built.stays _

/-- Every read of a byte array stays. -/
theorem ByteArrayOp.Step.stays {op : ByteArrayOp} (step : op.Step values state later result) :
    Stays values state later result := by
  cases op with
  | size | usize =>
      obtain ⟨_, _, _, _, _, -, -, -, -, rfl, rfl⟩ := step
      exact stays_same _ _ fun _ => trivial
  | get | uget =>
      obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, rfl, rfl⟩ := step
      exact stays_same _ _ fun _ => trivial
  | validate | hash =>
      obtain ⟨_, _, _, _, _, -, -, -, rfl, rfl⟩ := step
      exact stays_same _ _ fun _ => trivial
  | sliceEq =>
      obtain ⟨_, _, _, _, -, -, -, rfl, rfl⟩ := step
      exact stays_same _ _ fun _ => trivial
  | decEq | decLt =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, rfl, rfl⟩ := step
      exact stays_same _ _ fun _ => trivial

/-- Every read of a float array stays. -/
theorem FloatOp.Step.stays {op : FloatOp} (step : op.Step values state later result) :
    Stays values state later result := by
  cases op with
  | size | usize =>
      obtain ⟨_, _, _, _, _, -, -, -, -, rfl, rfl⟩ := step
      exact stays_same _ _ fun _ => trivial
  | get | uget =>
      obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, rfl, rfl⟩ := step
      exact stays_same _ _ fun _ => trivial

/-- The release of a string stays within `S` and `N`. -/
theorem _root_.CertiLean.Runtime.State.Within.releaseString {S : Address → Prop} {N : Name → Prop}
    (within : state.Within S N) {address : Address} {object : HeapObject} {exclusive : Bool}
    (give : ReleaseString address object state exclusive later) : later.Within S N := by
  cases give with
  | free => exact within.erase _
  | drop _ run => exact within.decrementNonfinal run

mutual

/-- **Building an answer stays**: it allocates objects of its parts, and shares only arguments. -/
theorem Answer.run_within {S : Address → Prop} {N : Name → Prop} {args : List Value}
    (held : ∀ value ∈ args, value.In S) : ∀ (x : Answer) {state : State}, state.Within S N →
      (x.run args state).1.Within S N ∧ (x.run args state).2.In S
  | .argument i, _, within => by
      refine ⟨within, ?_⟩
      rw [Answer.run, List.getD_eq_getElem?_getD]
      cases found : args[i]? with
      | none => trivial
      | some value => exact held value (List.mem_of_getElem? found)
  | .scalar _, _, within | .tagged _, _, within => ⟨within, trivial⟩
  | .integer _, _, within | .natural _, _, within => by
      rw [Answer.run]
      split
      · exact ⟨within, trivial⟩
      · exact within.allocate (.leaf rfl nofun)
  | .text _, _, within | .bytes .., _, within | .external .., _, within | .task _, _, within =>
      within.allocate (.leaf rfl nofun)
  | .promise _, _, within =>
      have task := within.allocate (object := Answer.taskObject false .promised) (.leaf rfl nofun)
      task.1.allocate ⟨fun _ held => List.mem_singleton.mp held ▸ task.2, nofun⟩
  | .node _ xs _, _, within =>
      have parts := Answer.runs_within held xs within
      parts.1.allocate (.constructor parts.2)
  | .array _ xs, _, within =>
      have parts := Answer.runs_within held xs within
      parts.1.allocate (.array parts.2)

/-- Building the answers of a list stays. -/
theorem Answer.runs_within {S : Address → Prop} {N : Name → Prop} {args : List Value}
    (held : ∀ value ∈ args, value.In S) : ∀ (xs : List Answer) {state : State}, state.Within S N →
      (Answer.runs args xs state).1.Within S N ∧ ∀ value ∈ (Answer.runs args xs state).2, value.In S
  | [], _, within => ⟨within, nofun⟩
  | x :: xs, _, within =>
      have first := Answer.run_within held x within
      have rest := Answer.runs_within held xs first.1
      ⟨rest.1, fun _ member => (List.mem_cons.mp member).elim (fun same => same ▸ first.2) (rest.2 _)⟩

end

/-- The arguments of the C call are arguments of the Lean call. -/
theorem ForeignCall.Reads.subset {s : State} : ∀ {ps : List ForeignParam} {vs args : List Value}
    {inputs : List Answer}, ForeignCall.Reads s ps vs args inputs → args ⊆ vs
  | [], _, _, _, ⟨_, args, _⟩ => args ▸ List.nil_subset _
  | p :: _, _, _, _, ⟨_, _, same, more⟩ => by
      subst same
      split at more
      · exact fun _ member => List.mem_cons_of_mem _ (more.subset member)
      · obtain ⟨_, _, _, rfl, -, -, more⟩ := more
        exact List.cons_subset_cons _ more.subset

/-- Releases of a list of values stay within `S` and `N`. -/
theorem ForeignCall.Releases.within {S : Address → Prop} {N : Name → Prop} :
    ∀ {values : List Value} {state later : State}, ForeignCall.Releases values state later →
      state.Within S N → later.Within S N
  | [], _, _, same, within => same ▸ within
  | _ :: _, _, _, ⟨_, first, rest⟩, within => rest.within (within.release first)

/-- Sharing the objects that some values reach stays within `S` and `N`. -/
theorem _root_.CertiLean.Runtime.ShareRun.within {S : Address → Prop} {N : Name → Prop}
    {values : List Value} {state later : State} (run : ShareRun state values later)
    (within : state.Within S N) : later.Within S N := by
  induction run with
  | done => exact within
  | tagged _ ih | skip _ _ _ ih => exact ih within
  | mark found _ _ _ ih => exact ih (within.references found _)

/-- The object of a cell with a value in `S` is in `S`, and it is no closure. -/
theorem CellKind.object_in {S : Address → Prop} {N : Name → Prop} (kind : CellKind) {value : Value}
    (held : value.In S) : (kind.object value).payload.In S N := by
  cases kind <;> exact ⟨fun other member => by
    simp only [CellKind.object, Payload.values, TaskState.values, Option.toList, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    exact member ▸ held, nofun⟩

/-- **The changes of other threads stay** within `S` and `N` when the values that they store are in `S`. They
make no closure. -/
theorem Change.Run.within {S : Address → Prop} {N : Name → Prop} {changes : List Change}
    (run : Change.Run Change.Step changes state later)
    (held : ∀ change ∈ changes, ∀ value ∈ change.stores, value.In S) (within : state.Within S N) :
    later.Within S N := by
  induction run with
  | nil => exact within
  | cons first _ rest =>
      refine rest (fun change member => held change (List.mem_cons_of_mem _ member)) ?_
      have held := held _ List.mem_cons_self
      cases first with
      | count found => exact within.references found _
      | free => exact within.erase _
      | make _ _ shares => exact ShareRun.within shares (Answer.run_within held _ within).1
      | @cell _ _ kind _ _ shares =>
          exact ShareRun.within shares (within.allocate (kind.object_in (held _ List.mem_cons_self))).1
      | finish => exact within.replace fun _ => ⟨held, nofun⟩
      | write => exact within.replace fun _ => ⟨held, nofun⟩
      | force =>
          exact within.replace fun _ => ⟨fun value member => held value (by
            rwa [Payload.values, Option.toList_none, List.append_nil] at member), nofun⟩

/-- **Every step of a foreign call stays**: the call builds its answer of new objects and of arguments,
and beyond that only raises and lowers counts and makes them thread-shared. -/
theorem ForeignCall.StepWith.stays {c : ForeignCall} {allowed : List Answer → Answer → Prop}
    (step : c.StepWith allowed values state later result) : Stays values state later result := by
  intro S N within held
  obtain ⟨_, _, x, _, _, _, reads, -, -, -, increments, releases, given, run⟩ := step
  have built := x.run_within (fun _ member => held _ (reads.subset member))
    (given.within (releases.within (within.increments increments)))
  rwa [run] at built

/-- **Every step of an operation of a runtime table stays.** The reads, the tests and the functions
on scalars return a scalar, the numbers and the strings are new objects, a write returns the array
that it writes or a new one, and a cell holds or gives its contents, also when a write exchanges
them. A promise gives its task, and the task gets the value that it is resolved with. -/
theorem RuntimeTable.stays {kind : RuntimeTable} {op : kind.Op}
    (step : kind.table.Step op values state later result) : Stays values state later result := by
  cases kind with
  | bytes => exact ByteArrayOp.Step.stays (op := op) step
  | floats => exact FloatOp.Step.stays (op := op) step
  | writes =>
      change ByteWriteOp at op
      have written (step : ByteWriteOp.WriteStep op values state later result) :
          Stays values state later result := by
        obtain ⟨edit, address, _, _, _, -, rfl, lookup, -, bytes, -, run⟩ := step
        intro S N within held
        have array : S address := by
          cases edit <;> exact held (.heap address) (by simp [ByteWriteOp.Edit.arguments])
        cases run with
        | skip => exact ⟨within, array⟩
        | write => exact ⟨within.replace fun _ => .leaf rfl nofun, array⟩
        | copy _ _ _ _ drop => exact (within.decrement drop).allocate (.leaf rfl nofun)
      cases op with
      | read op => exact ByteArrayOp.Step.stays (op := op) step
      | push => exact written step
      | copySlice => exact written step
      | getBang =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
          exact stays_same _ _ fun _ => trivial
      | empty =>
          obtain ⟨_, _, _, rfl, rfl⟩ := step
          exact .leaf _ rfl nofun
  | numbers =>
      change NumberOp at op
      cases op with
      | trailingZeros | natTrailingZeros =>
          obtain ⟨_, _, -, -, -, evaluation⟩ := step
          exact evaluation.stays _
      | toInt =>
          obtain ⟨_, -, built⟩ := step
          exact built.stays _
      | negSucc =>
          obtain ⟨_, _, _, -, -, drop, built⟩ := step
          exact fun _ _ within held => built.stays _ (within.decrement drop) held
      | ofNatLT =>
          obtain ⟨_, _, _, -, -, _, rfl, rfl⟩ := step
          exact stays_same _ _ fun _ => trivial
      | mixHash word =>
          obtain ⟨_, _, -, rfl, rfl⟩ := step
          exact stays_same _ _ fun _ => by cases word <;> trivial
      | platformBits | platformFlag =>
          obtain ⟨-, rfl, rfl⟩ := step
          exact stays_same _ _ fun _ => trivial
      | constant q =>
          obtain ⟨-, rfl, rfl⟩ := step
          exact stays_same _ _ fun _ => by cases q <;> trivial
  | ip =>
      change IPOp at op
      obtain ⟨_, _, input, -, -, -, -, run⟩ := step
      cases op with
      | parse p =>
          simp only [IPOp.run] at run
          revert run
          cases p.read input with
          | none =>
              intro run
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj run
              exact stays_same _ _ fun _ => trivial
          | some address =>
              intro run S N within _
              have vector := within.allocate (object := IPOp.vector p address)
                (.array fun value member => by
                  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
                  trivial)
              have built := vector.1.allocate (object := .initialConstructor IPOp.someInfo
                  [(state.allocate (IPOp.vector p address)).2])
                (.constructor fun value member => List.mem_singleton.mp member ▸ vector.2)
              have same : (state.allocate (IPOp.vector p address)).1.allocate
                  (.initialConstructor IPOp.someInfo
                    [(state.allocate (IPOp.vector p address)).2]) = (later, result) := run
              rw [same] at built
              exact built
      | render =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj run
          exact .leaf _ rfl nofun
  | scalars =>
      change ScalarOp at op
      obtain ⟨rfl, call⟩ := step
      obtain ⟨_, -, call⟩ := Option.bind_eq_some_iff.1 call
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 call
      exact stays_same _ _ fun _ => trivial
  | names =>
      change NameOp at op
      cases op with
      | beq =>
          obtain ⟨_, _, _, _, _, -, -, -, rfl, rfl⟩ := step
          exact stays_same _ _ fun _ => trivial
      | hash =>
          obtain ⟨_, _, -, -, rfl, rfl⟩ := step
          exact stays_same _ _ fun _ => trivial
  | allocations =>
      change FreshCall at op
      obtain ⟨_, -, -, rfl, rfl⟩ := step
      cases op <;> exact .leaf _ rfl nofun
  | owners =>
      change OwnedOp at op
      cases op with
      | exclusive =>
        obtain ⟨rfl, _, rfl⟩ := OwnerOp.Step.result (op := .exclusive) step
        exact stays_same _ _ fun _ => trivial
      | setBang =>
        obtain ⟨_, _, _, _, rfl, store⟩ := step
        intro S N within held
        refine ArrayOp.CountedStep.stays store within fun value member => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl <;> first | trivial | exact held _ (by simp)
  | arrayMarks =>
      obtain ⟨rfl, mem⟩ := ArrayHeaderOp.Step.result (op := op) step
      exact fun _ _ within held => ⟨within, held _ mem⟩
  | promises =>
      change PromiseOp at op
      intro S N within held
      cases op with
      | resolve =>
          obtain ⟨_, _, value, _, _, rfl, -, rfl, -, step⟩ := step
          have built := within.allocate (object := PromiseOp.someObject value)
            (.constructor fun _ member => List.mem_singleton.mp member ▸ held value (by simp))
          cases step with
          | first shares _ same =>
              exact ⟨same ▸ (ShareRun.within shares built.1).replace fun _ =>
                ⟨fun _ member => List.mem_singleton.mp member ▸ built.2, nofun⟩, trivial⟩
          | later _ drop => exact ⟨built.1.release drop, trivial⟩
      | result =>
          obtain ⟨_, promise, _, rfl, rfl, ⟨_, _, lookup, -, payload⟩, increment⟩ := step
          have object := within.objects (held (.heap promise) (by simp)) lookup
          rw [payload] at object
          exact ⟨within.increment increment, object.values _ List.mem_cons_self⟩
  | waits =>
      change WaitOp at op
      intro S N within held
      have value {a : Address} {o : HeapObject} (task : PromiseOp.TaskAt state a o (.finished result))
          (member : S a) : result.In S := by
        have object := within.objects member task.found
        rw [task.payload] at object
        exact object.values _ List.mem_cons_self
      have left {a : Address} (leaves : WaitOp.Leaves a result state later) : later.Within S N := by
        obtain ⟨-, _, increment, drop | ⟨_, _, -, -, drop, -, rfl⟩⟩ := leaves
        · exact (within.increment increment).release drop
        · exact ((within.increment increment).release drop).erase _
      cases op with
      | get =>
          obtain ⟨_, a, _, rfl, task, leaves⟩ := step
          exact ⟨left leaves, value task (held (.heap a) (by simp))⟩
      | wait =>
          obtain ⟨_, a, _, _, rfl, task, leaves⟩ := step
          exact ⟨left leaves, value task (held (.heap a) (by simp))⟩
      | any =>
          obtain ⟨_, list, _, _, rfl, -, first, increment⟩ := step
          refine ⟨within.increment increment, ?_⟩
          have member : list.In S := held list (by simp)
          clear held
          induction first with
          | here cell cons task =>
              have object := within.objects member cell
              rw [cons] at object
              exact value task (object.values _ List.mem_cons_self)
          | later cell cons _ _ _ rest =>
              have object := within.objects member cell
              rw [cons] at object
              exact rest (object.values _ (List.mem_cons_of_mem _ List.mem_cons_self))
      | option =>
          obtain ⟨_, _, a, _, rfl, lookup, payload, leaves⟩ := step
          have object := within.objects (held (.heap a) (by simp)) lookup
          rw [payload] at object
          exact ⟨left leaves, object.values _ List.mem_cons_self⟩
  | refs =>
      change RefOp at op
      intro S N within held
      have taken {address : Address} {value : Value} {middle : State}
          (takes : RefOp.Takes address value state middle) : middle.Within S N := by
        obtain ⟨_, -, ⟨-, rfl⟩ | ⟨-, shares⟩⟩ := takes
        · exact within
        · exact ShareRun.within shares within
      have written {address : Address} {old new : Option Value} {state : State}
          (within : state.Within S N) (writes : RefOp.Writes address old new state later)
          (stored : ∀ value ∈ new, value.In S) : later.Within S N := by
        obtain ⟨_, _, -, -, -, rfl⟩ := writes
        exact within.replace fun _ => ⟨fun _ member => stored _ (Option.mem_toList.mp member), nofun⟩
      have read {address : Address} {value : Value} {new : Option Value} {state : State}
          (within : state.Within S N) (member : S address)
          (writes : RefOp.Writes address (some value) new state later) : value.In S := by
        obtain ⟨_, _, lookup, -, contents, -⟩ := writes
        have object := within.objects member lookup
        rw [contents] at object
        exact object.values _ List.mem_cons_self
      cases op with
      | token =>
          obtain ⟨_, _, -, -, rfl, rfl⟩ := step
          exact ⟨within, trivial⟩
      | make kind =>
          obtain ⟨value, arguments, -, allocated⟩ := step
          have new : value.In S := by
            cases kind <;> simp only [RefOp.Args] at arguments
            case ref =>
              obtain ⟨_, _, _, rfl⟩ := arguments
              exact held _ (by simp)
            all_goals
              obtain ⟨_, rfl⟩ := arguments
              exact held _ (by simp)
          have built := within.allocate (kind.object_in new)
          rwa [allocated] at built
      | get =>
          obtain ⟨_, _, _, _, _, _, rfl, lookup, -, contents, increment⟩ := step
          have object := within.objects (held (.heap _) (by simp)) lookup
          rw [contents] at object
          exact ⟨within.increment increment, object.values _ List.mem_cons_self⟩
      | swap =>
          obtain ⟨_, _, _, _, _, _, rfl, -, -, takes, writes⟩ := step
          exact ⟨written (taken takes) writes fun _ member =>
              Option.mem_some_iff.mp member ▸ held _ (by simp),
            read (taken takes) (held (.heap _) (by simp)) writes⟩
      | take =>
          obtain ⟨_, _, _, _, rfl, -, writes⟩ := step
          exact ⟨written within writes nofun, read within (held (.heap _) (by simp)) writes⟩
      | put =>
          obtain ⟨_, _, _, _, _, _, rfl, -, rfl, takes, writes⟩ := step
          exact ⟨written (taken takes) writes fun _ member =>
              Option.mem_some_iff.mp member ▸ held _ (by simp), trivial⟩
  | stringTests =>
      obtain ⟨_, _, _, _, -, -, -, rfl, rfl⟩ := step
      exact stays_same _ _ fun _ => trivial
  | freshBytes =>
      change FreshBytesOp at op
      intro S N within _
      obtain ⟨value, _, text, middle, -, -, -, -, first, rfl, last⟩ := step
      have drop {enabled : Bool} {before after : State} (within : before.Within S N)
          (step : FreshBytesOp.Drop enabled value before after) : after.Within S N := by
        cases enabled
        · exact (show after = before from step) ▸ within
        · exact within.release step
      have built := (drop within first).allocate (object := op.object text) (by
        unfold FreshBytesOp.object
        split <;> exact .leaf rfl nofun)
      exact ⟨drop built.1 last, built.2⟩
  | panics =>
      change PanicOp at op
      cases op
      obtain ⟨_, _, _, _, rfl, -, taken, release⟩ := step
      exact fun _ _ within held => ⟨(within.increment taken).release release, held _ (by simp)⟩
  | stringWrites =>
      change StringWriteOp at op
      intro S N within held
      obtain ⟨address, object, text, old, rest, rfl, lookup, payload, tag, other, call⟩ := step
      have self : S address := held (.heap address) List.mem_cons_self
      have write {rule : Option StringCopyRule} {out : String}
          (write : WriteString address object text old state rule out later result) :
          later.Within S N ∧ result.In S := by
        cases write with
        | inPlace => exact ⟨within.replace fun _ => .leaf rfl nofun, self⟩
        | copy _ give | unicode give =>
            exact (within.releaseString give).allocate (.leaf rfl nofun)
      have set {index : Value} {c : Char}
          (set : StringWriteOp.SetStep address object text old state index c later result) :
          later.Within S N ∧ result.In S := by
        cases index with
        | scalar => exact set.elim
        | heap => exact ⟨set.2.1 ▸ within, set.2.2 ▸ self⟩
        | tagged =>
            have effect := set.2
            split at effect
            · exact write effect
            · exact ⟨effect.1 ▸ within, effect.2 ▸ self⟩
      cases op <;> simp only at call
      · obtain ⟨_, _, _, _, _, step⟩ := call
        exact write step
      · obtain ⟨_, _, _, _, _, step⟩ := call
        exact write step
      · obtain ⟨_, _, step⟩ := call
        exact write step
      all_goals
        obtain ⟨_, _, _, _, _, step⟩ := call
        exact set step

/-- **A step of either family stays in what its arguments and the values that other threads store reach.** -/
theorem CallFamily.stays {gives : ForeignAnswers} {kind : CallFamily} {op : kind.Op} {S : Address → Prop}
    {N : Name → Prop} (given : ∀ value, gives.Stores value → value.In S)
    (step : kind.Step gives op values state later result) (within : state.Within S N)
    (held : ∀ value ∈ values, value.In S) : later.Within S N ∧ result.In S := by
  obtain ⟨x, others, ⟨first, own, last⟩, rfl, rfl, rfl, rfl⟩ := step.beside
  have stored : (∀ change ∈ x.before, ∀ value ∈ change.stores, value.In S) ∧
      ∀ change ∈ x.after, ∀ value ∈ change.stores, value.In S := by
    rcases others with ⟨before, after⟩ | others
    · rw [before, after]
      exact ⟨nofun, nofun⟩
    · exact ⟨fun change member value stored => given value ⟨_, x, others, change, .inl member, stored⟩,
        fun change member value stored => given value ⟨_, x, others, change, .inr member, stored⟩⟩
  have stays : Stays x.arguments x.entered x.left x.result := by
    cases kind with
    | fixed kind => exact RuntimeTable.stays (kind := kind) own
    | foreign => exact ForeignCall.StepWith.stays own
  have ⟨middle, inside⟩ := stays (first.within stored.1 within) held
  exact ⟨last.within stored.2 middle, inside⟩

end CertiLean.Source.Model

namespace CertiLean.Runtime

open Lean CertiLean.Source.Model

/-- **A call of the primitives with all tables stays when it is a call of a table**, in what its arguments and the
values that other threads store reach. -/
theorem Primitives.withTables_stays {gives : ForeignAnswers} {S : Address → Prop} {N : Name → Prop}
    (given : ∀ value, gives.Stores value → value.In S) {p : Primitives} {function : Name}
    {values : List Value} {state later : State} {result : Value}
    (call : (p.withTables gives).call function values state later result) :
    p.call function values state later result ∨
      (state.Within S N → (∀ value ∈ values, value.In S) → later.Within S N ∧ result.In S) := by
  rcases call with (((base | ⟨_, -, step⟩) | ⟨_, -, step⟩) | ⟨_, -, step⟩) | ⟨_, _, -, step⟩
  · exact .inl base
  · exact .inr fun within held => ArrayOp.CountedStep.stays step within held
  · exact .inr fun within held => NatCallOp.Step.stays step within held
  · exact .inr fun within held => ExactOp.Step.stays step within held
  · exact .inr (CallFamily.stays given step)

/-- **Every call of the source primitives of the counted route stays in what its arguments and the values that
other threads store reach.** -/
theorem _root_.CertiLean.Source.Model.routePrims_stays {externs : Externs} {smallTags : Bool}
    {S : Address → Prop} {N : Name → Prop} (given : ∀ value, externs.gives.Stores value → value.In S)
    {function : Name} {values : List Value} {state later : State} {result : Value}
    (call : (routePrims externs smallTags).call function values state later result)
    (within : state.Within S N) (held : ∀ value ∈ values, value.In S) :
    later.Within S N ∧ result.In S := by
  cases externs with
  | none => exact Prim.stays call within held
  | tables => exact (Primitives.withTables_stays given call).elim (Prim.stays · within held) (· within held)

end CertiLean.Runtime
