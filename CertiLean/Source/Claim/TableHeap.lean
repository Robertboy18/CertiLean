/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Claim.AllTables

/-!
# The heap changes of the calls of the tables

A step of an operation of a table of standard externs (`CallTable`) changes the heap in few ways: it
keeps the state, allocates a counted object, changes a count, releases a reference, or gives a new
payload to a counted object that is neither a constructor nor a big number. The changes that other threads make
at a call are of the same kinds. `State.TableStep` is the
relation that these changes generate. A law of the calls of all tables is proved once, on this
relation, and not once per operation.

* `ArrayOp.Step.tableStep`, `NatCallOp.Step.tableStep`, `ExactOp.Step.tableStep`,
  `RuntimeTable.tableStep`: every step of every table is a `State.TableStep`.
* `Change.Step.frame`: every change of another thread is one, and it keeps the locals of the calling thread.
* `LiteralEvaluation.tableStep`, `Source.Model.IntResult.tableStep`: so are the evaluation of a
  literal and the built result of an `Int` operation.
* `Primitives.withTables_call`: a call of `p.withTables gives` is a call of `p` or a `State.TableStep`.

All results hold for every state and all primitives. Proof scope: none by itself.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean CertiLean.Source.Model

/-- `state.TableStep later`: `later` is reached from `state` by the changes that the calls of the
tables make: an allocation of a counted object, an increment, a decrement, the free of a counted
object whose fields move into a copy, and a new payload for a counted object that is neither a
constructor nor a big number, in any number. -/
inductive State.TableStep : State → State → Prop
  /-- The state is kept. -/
  | refl (state : State) : TableStep state state
  /-- Two changes in sequence. -/
  | trans {first second third : State} (one : TableStep first second)
      (two : TableStep second third) : TableStep first third
  /-- A counted object is allocated. -/
  | allocate (state : State) (object : HeapObject)
      (counted : object.header.references ≠ .uncounted) : TableStep state (state.allocate object).1
  /-- A count is raised. -/
  | increment {value : Value} {count : Nat} {check persistent : Bool} {state later : State}
      (step : Increment value count check persistent state later) : TableStep state later
  /-- A count is lowered, and an object whose last reference goes is freed with its children. -/
  | decrement {value : Value} {count : Nat} {check persistent : Bool} {objects : Option Nat}
      {state later : State}
      (step : ReferenceDecrement value count check persistent objects state later) :
      TableStep state later
  /-- A counted object is freed, and the counts of its fields stay. -/
  | erase {state : State} {address : Address} {object : HeapObject}
      (lookup : state.heap address = some object)
      (counted : object.header.references ≠ .uncounted) :
      TableStep state (state.eraseObject address)
  /-- A counted object gets another count: this thread shares the object, or another thread takes or drops a
  reference to it. -/
  | count {state : State} {address : Address} {object : HeapObject} {references : RefCount}
      (lookup : state.heap address = some object)
      (counted : object.header.references ≠ .uncounted) (still : references ≠ .uncounted) :
      TableStep state (state.replaceObject address (object.withReferences references))
  /-- The payload of a counted object that is neither a constructor nor a big number is replaced. -/
  | payload {state : State} {address : Address} {object : HeapObject} (payload : Payload)
      (lookup : state.heap address = some object)
      (counted : object.header.references ≠ .uncounted)
      (notConstructor : ∀ objects words bytes, object.payload ≠ .constructor objects words bytes)
      (notBig : ∀ number, object.payload ≠ .mpz number) :
      TableStep state (state.replaceObject address { object with payload })

/-- Sharing the objects that some values reach is a `State.TableStep`. -/
theorem ShareRun.tableStep {state later : State} {values : List Value}
    (run : ShareRun state values later) : state.TableStep later := by
  have counted {o : HeapObject} {n : Nat} (single : o.header.references = .singleThreaded n) :
      o.header.references ≠ .uncounted := by rw [single]; nofun
  induction run with
  | done => exact .refl _
  | tagged _ ih | skip _ _ _ ih => exact ih
  | mark found single _ _ ih =>
    exact .trans (.count found (counted single) fun same =>
      counted single (RefCount.of_share_uncounted same)) ih

/-- A value that a reference takes is shared or stays as it is. -/
theorem _root_.CertiLean.Source.Model.RefOp.Takes.tableStep {address : Address} {value : Value}
    {state later : State} (takes : RefOp.Takes address value state later) : state.TableStep later := by
  obtain ⟨_, _, ⟨-, rfl⟩ | ⟨-, shares⟩⟩ := takes
  · exact .refl _
  · exact ShareRun.tableStep shares

/-- A write of a reference in place gives a counted object a new payload. -/
theorem _root_.CertiLean.Source.Model.RefOp.Writes.tableStep {address : Address} {old new : Option Value}
    {state later : State} (writes : RefOp.Writes address old new state later) : state.TableStep later := by
  obtain ⟨_, _, found, count, payload, rfl⟩ := writes
  exact .payload _ found (fun none => by rw [none] at count; cases count)
    (fun _ _ _ => by rw [payload]; nofun) fun _ => by rw [payload]; nofun

/-- The evaluation of a literal is a `State.TableStep`: it keeps the state or allocates a counted
object. -/
theorem LiteralEvaluation.tableStep {limits : RuntimeLimits} {literal : Compiler.LCNF.LitValue}
    {state later : State} {value : Value}
    (evaluation : LiteralEvaluation limits literal state later value) : state.TableStep later := by
  cases evaluation with
  | natMPZ => exact .allocate _ _ (by simp [HeapObject.initialMPZ])
  | string => exact .allocate _ _ (by simp [HeapObject.initialString])
  | _ => exact .refl _

/-- The built result of an `Int` operation is a `State.TableStep`: a small integer keeps the state,
another one allocates a big number. -/
theorem _root_.CertiLean.Source.Model.IntResult.tableStep {state later : State} {number : Int}
    {value : Value} (result : IntResult state number later value) : state.TableStep later := by
  rcases result with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact .refl _
  · exact .allocate _ _ (by simp [intObject, HeapObject.initialMPZ])

/-- **Every step of an operation of the `Array` table is a `State.TableStep`.** It keeps the state,
allocates its result, increments the element that it returns or copies, or writes in place the
payload of an array object. -/
theorem _root_.CertiLean.Source.Model.ArrayOp.Step.tableStep {op : ArrayOp} {values : List Value}
    {state later : State} {result : Value} (step : op.Step values state later result) :
    state.TableStep later := by
  have write {address : Address} {object : HeapObject} {size capacity : Nat}
      {elements : List Value} (payload : Payload) (lookup : state.heap address = some object)
      (one : object.header.references = .singleThreaded 1)
      (array : object.payload = .array size capacity elements) :
      state.TableStep (state.replaceObject address { object with payload }) :=
    .payload payload lookup (by rw [one]; exact nofun) (fun _ _ _ same => by cases array ▸ same)
      fun _ same => by cases array ▸ same
  cases op with
  | mkEmpty | emptyWithCapacity =>
      obtain ⟨_, _, _, _, allocated⟩ := step
      obtain ⟨rfl, -⟩ := Prod.mk.inj allocated
      exact .allocate _ _ (by simp [arrayObject])
  | replicate =>
      obtain ⟨_, _, _, _, _, _, _, _, allocated, increment⟩ := step
      obtain ⟨rfl, -⟩ := Prod.mk.inj allocated
      exact .trans (.allocate _ _ (by simp [arrayObject])) (.increment increment)
  | extract | rawExtract | internalExtract =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, allocated⟩ := step
      obtain ⟨rfl, -⟩ := Prod.mk.inj allocated
      exact .allocate _ _ (by simp [HeapObject.initialString])
  | push =>
      obtain ⟨_, _, _, _, _, _, _, _, lookup, one, array, _, _, rfl, _⟩ := step
      exact write _ lookup one array
  | set | uset =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, lookup, one, array, _, _, _, rfl, _⟩ := step
      exact write _ lookup one array
  | pop =>
      obtain ⟨_, _, _, _, _, _, _, lookup, one, array, _, rfl, _⟩ := step
      exact write _ lookup one array
  | swap =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, lookup, one, array, _, _, rfl, _⟩ := step
      exact write _ lookup one array
  | swapIfInBounds =>
      obtain ⟨_, _, _, _, _, _, _, _, _, lookup, array, _, swapped⟩ := step
      obtain ⟨_, _, one, _, _, rfl⟩ | ⟨_, rfl⟩ := swapped
      · exact write _ lookup one array
      · exact .refl _
  | getInternal | uget | getBang =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, increment⟩ := step
      exact .increment increment
  | thunkGet =>
      obtain ⟨_, _, _, _, _, _, _, _, increment⟩ := step
      exact .increment increment
  | getBorrowed | ugetBorrowed | getBangBorrowed =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact .refl _
  | size | usize | utf8ByteSize =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
      exact .refl _
  | decEq =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
      exact .refl _
  | utf8Get | utf8Next | utf8Prev | internalGet | internalNext =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
      exact .refl _
  | utf8Byte | decodeChar | internalByte =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
      exact .refl _
  | posNext =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
      exact .refl _
  | atEnd | internalAtEnd =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
      exact .refl _
  | length | internalLength =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
      exact .refl _
  | rawNextFast | rawGetFast =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
      exact .refl _
  | memcmp | memcmpLt | memcmpCompare =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, rfl, _⟩ := step
      exact .refl _

/-- The release of at most one value is a `State.TableStep`. -/
theorem SynchronousRelease.tableStep {value? : Option Value} {state later : State}
    (release : SynchronousRelease value?.toList state [] later) : state.TableStep later := by
  cases value? with
  | none =>
    cases release with
    | refl => exact .refl _
    | tail step => cases step
  | some value =>
    cases value with
    | heap address => exact .decrement (.genericHeap (check := true) rfl release)
    | tagged payload =>
      cases release with
      | tail step rest =>
        cases step
        cases rest with
        | refl => exact .refl _
        | tail step => cases step
    | _ => cases release with | tail step => cases step

/-- Increments of a list of values are a `State.TableStep`. -/
theorem Increments.tableStep {values : List Value} {state later : State}
    (increments : Increments values state later) : state.TableStep later := by
  induction increments with
  | nil => exact .refl _
  | cons first _ rest => exact .trans (.increment first) rest

/-- **The copy of an array is a `State.TableStep`.** An array with one reference is freed and its
elements move into the copy. Otherwise the elements get one reference more, and the array loses
one. -/
theorem _root_.CertiLean.Source.Model.CopiesArray.tableStep
    {rule : CompCert.V318.Concrete.Runtime.Contract.CopyRule} {address copy : Address}
    {state later : State} (copies : CopiesArray rule address state later copy) :
    state.TableStep later := by
  obtain ⟨_, _, _, _, -, -, -, -, takes, allocated⟩ := copies
  obtain ⟨rfl, -⟩ := Prod.mk.inj allocated
  refine .trans ?_ (.allocate _ _ (by simp [arrayObject]))
  cases takes with
  | moved lookup exclusive => exact .erase lookup (by rw [exclusive]; exact nofun)
  | shared _ _ increments drop =>
    refine .trans increments.tableStep ?_
    cases drop with
    | heap lookup less =>
      exact .decrement (.genericHeap (check := true) rfl (.tail (.nonfinal lookup less) (.refl _ _)))

/-- **Every write of an array in place is a `State.TableStep`**: the write of the payload, and the
release of the element that is overwritten or dropped. -/
theorem _root_.CertiLean.Source.Model.ArrayOp.WriteStep.tableStep {op : ArrayOp}
    {values : List Value} {state later : State} {result : Value}
    (write : op.WriteStep values state later result) : state.TableStep later := by
  have payload {state : State} {address : Address} {object : HeapObject} {size capacity : Nat}
      {elements : List Value} (payload : Payload) (lookup : state.heap address = some object)
      (one : object.header.references = .singleThreaded 1)
      (array : object.payload = .array size capacity elements) :
      state.TableStep (state.replaceObject address { object with payload }) :=
    .payload payload lookup (by rw [one]; exact nofun) (fun _ _ _ same => by cases array ▸ same)
      fun _ same => by cases array ▸ same
  have stored {address : Address} {index : Nat} {value : Value}
      (stores : StoresElement address index value state later) : state.TableStep later := by
    obtain ⟨_, _, _, _, old, _, -, one, array, -, -, -, release, lookup, rfl⟩ := stores
    exact .trans (SynchronousRelease.tableStep (value? := some old) release)
      (payload _ lookup one array)
  unfold ArrayOp.WriteStep at write
  split at write
  · obtain ⟨_, _, _, _, _, -, stores, -⟩ := write
    exact stored stores
  · obtain ⟨_, _, _, _, _, -, stores, -⟩ := write
    exact stored stores
  · obtain ⟨_, _, -, ⟨_, _, _, _, lookup, one, array, release⟩, -⟩ := write
    exact .trans (payload _ lookup one array) release.tableStep
  · exact ArrayOp.Step.tableStep write
  · exact ArrayOp.Step.tableStep write

/-- **Every step of an operation of the `Array` table on arrays with any number of references is a
`State.TableStep`.** -/
theorem _root_.CertiLean.Source.Model.ArrayOp.CountedStep.tableStep {op : ArrayOp}
    {values : List Value} {state later : State} {result : Value}
    (step : op.CountedStep values state later result) : state.TableStep later := by
  rcases step.cases with step | ⟨_, -, write | ⟨_, _, _, _, _, -, copies, write⟩⟩
  · exact ArrayOp.Step.tableStep step
  · exact write.tableStep
  · exact .trans copies.tableStep write.tableStep

/-- **Every step of an exported `Nat` function is a `State.TableStep`**: it evaluates a `Nat`
literal. -/
theorem _root_.CertiLean.Source.Model.NatCallOp.Step.tableStep {op : NatCallOp}
    {values : List Value} {state later : State} {result : Value}
    (step : op.Step values state later result) : state.TableStep later :=
  have ⟨_, _, _, evaluation⟩ := step
  evaluation.tableStep

/-- **Every step of an exact quotient is a `State.TableStep`**: it builds a number. -/
theorem _root_.CertiLean.Source.Model.ExactOp.Step.tableStep {op : ExactOp} {values : List Value}
    {state later : State} {result : Value} (step : op.Step values state later result) :
    state.TableStep later := by
  cases op with
  | nat =>
      obtain ⟨_, _, _, _, _, -, -, -, -, evaluation⟩ := step
      exact evaluation.tableStep
  | int =>
      obtain ⟨_, _, _, _, _, -, -, -, -, built⟩ := step
      exact built.tableStep

/-- **Giving a task its value is a `State.TableStep`**: the object `some v` is allocated and shared, and it is
the new payload of the task. A task that has its value keeps it, and the new object is released. -/
theorem _root_.CertiLean.Source.Model.PromiseOp.Resolves.tableStep {value : Value} {task : Address}
    {state later : State} (step : PromiseOp.Resolves value task state later) :
    state.TableStep later := by
  have made : state.TableStep (state.allocate (PromiseOp.someObject value)).1 :=
    .allocate _ _ (by simp [PromiseOp.someObject, Answer.record])
  cases step with
  | first shares held same =>
      subst same
      obtain ⟨_, counted⟩ := held.counted
      exact .trans made (.trans (ShareRun.tableStep shares) (.payload _ held.found
        (fun none => by rw [none] at counted; cases counted)
        (fun _ _ _ => by rw [held.payload]; nofun) fun _ => by rw [held.payload]; nofun))
  | later _ drop => exact .trans made (SynchronousRelease.tableStep (value? := some _) drop)

/-- **Every step of an operation of a runtime table is a `State.TableStep`.** The reads of scalar
arrays, the hashes and the functions on scalars keep the state, the numbers and the addresses build
their result, and a write of a byte array writes in place, or releases the old array and allocates
the new one. -/
theorem _root_.CertiLean.Source.Model.RuntimeTable.tableStep {kind : RuntimeTable} {op : kind.Op}
    {values : List Value} {state later : State} {result : Value}
    (step : kind.table.Step op values state later result) : state.TableStep later := by
  cases kind with
  | bytes => exact ByteArrayOp.Step.same (op := op) step ▸ .refl _
  | floats => exact FloatOp.Step.same (op := op) step ▸ .refl _
  | writes =>
      change ByteWriteOp at op
      have written (step : ByteWriteOp.WriteStep op values state later result) :
          state.TableStep later := by
        obtain ⟨_, _, _, _, _, -, -, lookup, -, bytes, -, run⟩ := step
        cases run with
        | skip => exact .refl _
        | write _ _ one =>
            exact .payload _ lookup (by rw [one]; exact nofun)
              (fun _ _ _ same => by cases bytes ▸ same) fun _ same => by cases bytes ▸ same
        | copy _ _ _ _ drop =>
            exact .trans (.decrement drop) (.allocate _ _ (by simp [ByteWriteOp.buffer]))
      cases op with
      | read op => exact ByteArrayOp.Step.same (op := op) step ▸ .refl _
      | push => exact written step
      | copySlice => exact written step
      | getBang =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
        exact .refl _
      | empty =>
        obtain ⟨_, _, _, rfl, _⟩ := step
        exact .allocate _ _ (by simp [ScalarKind.empty])
  | numbers =>
      change NumberOp at op
      cases op with
      | trailingZeros | natTrailingZeros =>
          obtain ⟨_, _, -, -, -, evaluation⟩ := step
          exact evaluation.tableStep
      | toInt =>
          obtain ⟨_, -, built⟩ := step
          exact built.tableStep
      | negSucc =>
          obtain ⟨_, _, _, -, -, drop, built⟩ := step
          exact .trans (.decrement drop) built.tableStep
      | ofNatLT =>
          obtain ⟨_, _, _, -, -, _, rfl, -⟩ := step
          exact .refl _
      | mixHash =>
          obtain ⟨_, _, -, rfl, -⟩ := step
          exact .refl _
      | platformBits | platformFlag | constant =>
          obtain ⟨-, rfl, -⟩ := step
          exact .refl _
  | ip =>
      change IPOp at op
      obtain ⟨_, _, input, -, -, -, -, run⟩ := step
      obtain rfl : (op.run input state).1 = later := congrArg Prod.fst run
      cases op with
      | parse p =>
          simp only [IPOp.run]
          cases p.read input with
          | none => exact .refl _
          | some address =>
              exact .trans (.allocate _ _ (by simp [IPOp.vector, arrayObject]))
                (.allocate _ _ (by simp [HeapObject.initialConstructor]))
      | render => exact .allocate _ _ (by simp [HeapObject.initialString])
  | scalars =>
      obtain ⟨rfl, -⟩ := step
      exact .refl _
  | names =>
      obtain rfl := NameOp.Step.state_eq (op := op) step
      exact .refl _
  | allocations =>
      change FreshCall at op
      obtain ⟨_, -, -, rfl, -⟩ := step
      cases op <;> exact .allocate _ _ (by simp [FreshCall.object, ScalarKind.empty,
        HeapObject.initialString])
  | owners =>
      change OwnedOp at op
      cases op with
      | exclusive =>
        obtain ⟨rfl, -⟩ := OwnerOp.Step.result (op := .exclusive) step
        exact .refl _
      | setBang =>
        obtain ⟨_, _, _, _, -, store⟩ := step
        exact ArrayOp.CountedStep.tableStep store
  | arrayMarks =>
      obtain ⟨rfl, -⟩ := ArrayHeaderOp.Step.result (op := op) step
      exact .refl _
  | promises =>
      change PromiseOp at op
      cases op with
      | resolve =>
        obtain ⟨_, _, _, _, _, -, -, -, -, step⟩ := step
        exact step.tableStep
      | result =>
        obtain ⟨_, _, _, -, -, -, increment⟩ := step
        exact .increment increment
  | waits =>
      change WaitOp at op
      have left {a : Address} (leaves : WaitOp.Leaves a result state later) : state.TableStep later := by
        obtain ⟨-, _, increment, drop⟩ := leaves
        refine .trans (.increment increment) ?_
        rcases drop with drop | ⟨_, _, -, final, drop, found, rfl⟩
        · exact SynchronousRelease.tableStep (value? := some _) drop
        · exact .trans (SynchronousRelease.tableStep (value? := some _) drop)
            (.erase found fun eq => by rw [eq] at final; cases final)
      cases op with
      | get =>
        obtain ⟨_, _, _, -, -, leaves⟩ := step
        exact left leaves
      | wait =>
        obtain ⟨_, _, _, _, -, -, leaves⟩ := step
        exact left leaves
      | option =>
        obtain ⟨_, _, _, _, -, -, -, leaves⟩ := step
        exact left leaves
      | any =>
        obtain ⟨_, _, _, _, -, -, -, increment⟩ := step
        exact .increment increment
  | refs =>
      change RefOp at op
      cases op with
      | token =>
        obtain ⟨_, _, -, -, rfl, -⟩ := step
        exact .refl _
      | make k =>
        obtain ⟨_, -, -, eq⟩ := step
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact .allocate _ _ (by simp [CellKind.object])
      | get =>
        obtain ⟨_, _, _, _, _, _, -, -, -, -, inc⟩ := step
        exact .increment inc
      | swap | put =>
        obtain ⟨_, _, _, _, _, _, -, -, -, takes, writes⟩ := step
        exact .trans takes.tableStep writes.tableStep
      | take =>
        obtain ⟨_, _, _, _, -, -, writes⟩ := step
        exact writes.tableStep
  | stringTests =>
      obtain ⟨_, _, _, _, -, -, -, rfl, -⟩ := step
      exact .refl _
  | freshBytes =>
      change FreshBytesOp at op
      obtain ⟨v, _, t, mid, -, -, -, -, first, -, last⟩ := step
      have drop {b : Bool} {s s' : State} (h : FreshBytesOp.Drop b v s s') : s.TableStep s' := by
        cases b
        · change s' = s at h
          exact h.symm ▸ State.TableStep.refl _
        · exact SynchronousRelease.tableStep (value? := some v) h
      exact .trans (drop first) (.trans (.allocate mid (op.object t) (by
        unfold FreshBytesOp.object
        split <;> simp [byteArrayObject, HeapObject.initialString])) (drop last))
  | panics =>
      change PanicOp at op
      cases op
      obtain ⟨_, message, _, _, -, -, taken, release⟩ := step
      exact .trans (.increment taken) (SynchronousRelease.tableStep (value? := some message) release)
  | stringWrites =>
      rcases StringWriteOp.Step.effect (op := op) step with ⟨rfl, -⟩ |
        ⟨a, o, text, old, rule, out, found, payload, tag, other, write⟩
      · exact .refl _
      have release {exclusive middle} (give : ReleaseString a o state exclusive middle) :
          state.TableStep middle := by
        cases give with
        | free last => exact .erase found (by intro eq; rw [eq] at last; cases last)
        | drop _ run =>
          cases run with
          | heap lookup less =>
            exact .decrement (.genericHeap (check := true) rfl
              (.tail (.nonfinal lookup less) (.refl _ _)))
      cases write with
      | inPlace one =>
        have eq : stringObject out old = { o with payload := (stringObject out old).payload } := by
          obtain ⟨⟨rc, t, h⟩, data⟩ := o
          simp only at one tag other
          subst rc t h
          rfl
        rw [eq]
        exact .payload _ found (by rw [one]; exact nofun)
          (fun _ _ _ => by rw [payload]; exact nofun) (fun _ => by rw [payload]; exact nofun)
      | copy _ give | unicode give =>
        exact .trans (release give) (.allocate _ _ (by simp [stringObject, HeapObject.initialString]))

end CertiLean.Runtime

namespace CertiLean.Source.Model
open CertiLean.Runtime

namespace Answer

mutual

/-- Building an answer leaves the locals alone and changes the heap only by counted allocations. -/
theorem frame (args : List Value) : ∀ (x : Answer) (s : State),
    (∀ f, (x.run args s).1.read f = s.read f) ∧ s.TableStep (x.run args s).1
  | .argument _, _ | .scalar _, _ | .tagged _, _ => ⟨fun _ => rfl, .refl _⟩
  | .integer i, s => by
    rw [run]
    split
    · exact ⟨fun _ => rfl, .refl _⟩
    · exact ⟨fun _ => rfl, .allocate _ _ (by simp [intObject, HeapObject.initialMPZ])⟩
  | .natural n, s => by
    rw [run]
    split
    · exact ⟨fun _ => rfl, .refl _⟩
    · exact ⟨fun _ => rfl, .allocate _ _ (by simp [intObject, HeapObject.initialMPZ])⟩
  | .text _, _ => ⟨fun _ => rfl, .allocate _ _ (by simp [HeapObject.initialString])⟩
  | .bytes _ _, _ => ⟨fun _ => rfl, .allocate _ _ (by simp [byteObject])⟩
  | .external _ shared, _ =>
    ⟨fun _ => rfl, .allocate _ _ (by cases shared <;> simp [externalObject])⟩
  | .task _, _ => ⟨fun _ => rfl, .allocate _ _ (by simp [taskObject])⟩
  | .promise shared, _ => ⟨fun _ => rfl, .trans (.allocate _ _ (by simp [taskObject]))
      (.allocate _ _ (by cases shared <;> simp [promiseObject]))⟩
  | .node _ xs _, s =>
    have rest := frames args xs s
    ⟨rest.1, .trans rest.2 (.allocate _ _ (by simp [record]))⟩
  | .array _ xs, s =>
    have rest := frames args xs s
    ⟨rest.1, .trans rest.2 (.allocate _ _ (by simp [arrayObject]))⟩

/-- Building the trees of a list leaves the locals alone. -/
theorem frames (args : List Value) : ∀ (xs : List Answer) (s : State),
    (∀ f, (runs args xs s).1.read f = s.read f) ∧ s.TableStep (runs args xs s).1
  | [], _ => ⟨fun _ => rfl, .refl _⟩
  | x :: xs, s =>
    have head := frame args x s
    have tail := frames args xs (x.run args s).1
    ⟨fun f => (tail.1 f).trans (head.1 f), .trans head.2 tail.2⟩

end

end Answer

namespace ForeignCall

/-- Releases of a list of values keep the locals and are table operations. -/
theorem Releases.frame : ∀ {vs : List Value} {s t : State}, Releases vs s t →
    (∀ f, t.read f = s.read f) ∧ s.TableStep t
  | [], _, _, same => by cases same; exact ⟨fun _ => rfl, .refl _⟩
  | v :: _, _, _, ⟨_, first, rest⟩ =>
    ⟨fun f => (rest.frame.1 f).trans (first.preserves_read f),
      .trans (SynchronousRelease.tableStep (value? := some v) first) rest.frame.2⟩

/-- **A foreign call keeps every local**, and changes the heap only through table operations: new
references, releases and allocations. -/
theorem StepWith.frame {c : ForeignCall} {allowed : List Answer → Answer → Prop} {vs : List Value}
    {s t : State} {r : Value} (step : c.StepWith allowed vs s t r) :
    (∀ f, t.read f = s.read f) ∧ s.TableStep t := by
  obtain ⟨args, _, x, _, _, g, _, _, _, _, retained, released, given, eq⟩ := step
  have built := x.frame args g
  rw [eq] at built
  have dropped := Releases.frame released
  exact ⟨fun f => (built.1 f).trans ((given.keeps.2.1 f).trans ((dropped.1 f).trans (retained.reads f))),
    .trans retained.tableStep (.trans dropped.2 (.trans given.tableStep built.2))⟩

end ForeignCall

/-- **A change of another thread keeps the locals of the calling thread**, and it changes the heap as the calls of
the tables do. -/
theorem Change.Step.frame {c : Change} {s t : State} (step : c.Step s t) :
    (∀ x, t.read x = s.read x) ∧ s.TableStep t := by
  have counted {o : HeapObject} {n : Nat} (shared : o.header.references = .multiThreaded n) :
      o.header.references ≠ .uncounted := by rw [shared]; nofun
  cases step with
  | count found shared => exact ⟨fun _ => rfl, .count found shared.ne_uncounted (RefCount.ofShared_atomic _).ne_uncounted⟩
  | free found shared => exact ⟨fun _ => rfl, .erase found (counted shared)⟩
  | @make _ _ x args _ _ shares =>
    have built := x.frame args s
    exact ⟨fun f => (shares.keeps.2.1 f).trans (built.1 f), .trans built.2 (ShareRun.tableStep shares)⟩
  | cell _ shares =>
    exact ⟨shares.keeps.2.1, .trans (.allocate _ _ (by simp [CellKind.object])) (ShareRun.tableStep shares)⟩
  | finish found shared payload | write found shared payload | force found shared payload =>
    exact ⟨fun _ => rfl, .payload _ found (counted shared) (fun _ _ _ => by rw [payload]; nofun)
      fun _ => by rw [payload]; nofun⟩

/-- The changes of other threads keep the locals of the calling thread, and they change the heap as the calls of
the tables do. -/
theorem Change.Run.frame {cs : List Change} {s t : State} (run : Change.Run Change.Step cs s t) :
    (∀ x, t.read x = s.read x) ∧ s.TableStep t :=
  run.keeps (kept := fun s t : State => (∀ x, t.read x = s.read x) ∧ s.TableStep t)
    (fun _ => ⟨fun _ => rfl, .refl _⟩)
    (fun one two => ⟨fun x => (two.1 x).trans (one.1 x), .trans one.2 two.2⟩) Change.Step.frame

/-- A step of either family keeps the locals and changes the heap only through table operations, those of other
threads included. -/
theorem CallFamily.frame {gives : ForeignAnswers} {kind : CallFamily} {op : kind.Op} {vs s t r}
    (own : ∀ {u v}, kind.OwnStep gives op vs u v r → ∀ x, v.read x = u.read x)
    (step : kind.Step gives op vs s t r) : ∀ x, t.read x = s.read x := by
  obtain ⟨_, -, ⟨before, call, after⟩, rfl, rfl, rfl, rfl⟩ := step.beside
  exact fun x => (after.frame.1 x).trans ((own call x).trans (before.frame.1 x))

/-- A step of either family changes the heap only through table operations. -/
theorem CallFamily.tableStep {gives : ForeignAnswers} {kind : CallFamily} {op : kind.Op} {vs s t r}
    (step : kind.Step gives op vs s t r) : s.TableStep t := by
  obtain ⟨_, -, ⟨before, call, after⟩, rfl, rfl, rfl, rfl⟩ := step.beside
  refine .trans before.frame.2 (.trans ?_ after.frame.2)
  cases kind with
  | fixed k => exact RuntimeTable.tableStep (kind := k) call
  | foreign => exact (ForeignCall.StepWith.frame call).2

end CertiLean.Source.Model

namespace CertiLean.Runtime
open Lean CertiLean.Source.Model

/-! ## The calls of all tables -/

/-- **A call of the primitives with all tables is a call of the primitives or a
`State.TableStep`.** -/
theorem Primitives.withTables_call {gives : ForeignAnswers} {p : Primitives} {function : Name}
    {values : List Value} {state later : State} {result : Value}
    (call : (p.withTables gives).call function values state later result) :
    p.call function values state later result ∨ state.TableStep later := by
  rcases call with (((base | ⟨_, -, step⟩) | ⟨_, -, step⟩) | ⟨_, -, step⟩) | ⟨_, _, -, step⟩
  · exact .inl base
  · exact .inr (ArrayOp.CountedStep.tableStep step)
  · exact .inr (NatCallOp.Step.tableStep step)
  · exact .inr (ExactOp.Step.tableStep step)
  · exact .inr (CallFamily.tableStep step)

end CertiLean.Runtime
