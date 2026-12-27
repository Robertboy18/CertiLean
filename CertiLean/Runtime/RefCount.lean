/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Object

/-!
# Reference-count operations

The logical effect of the `lean.h` reference-count updates on the objects of
`Runtime.Object`. `RefCount.increment` adds to a counted reference count, becomes
`stuck` where Lean 4.37 stops counting (a single-threaded count reaching `2 ^ 31`, a
thread-shared one reaching `0x60000000`), and leaves `uncounted` and `stuck` unchanged.
`RefCount.decrementNonfinal` also leaves `uncounted` and `stuck` unchanged, lowers a count of
at least two by one, and is `none` on a count of one or zero; the final release is modeled
elsewhere. Both keep a count live (`RefCount.increment_live`,
`RefCount.decrementNonfinal_live`), and two increments are one by the sum
(`RefCount.increment_increment`).
`HeapObject.withReferences` replaces the count in a header and `State.replaceObject`
overwrites one heap object; `HeapObject.withReferences_valid` and
`State.replaceObject_wellFormed` show that a live count keeps an object valid and that
replacing an existing object by a valid one keeps a state well formed.

`Increment` and `DecrementNonfinal` are the step relations of the increments and non-final
decrements selected by `LCNF.EmitC`: with the persistent flag set the step does nothing, a
checked step ignores tagged immediates, and otherwise the value must be a heap object, whose
count is updated. `Increment.after_write_iff` shows that an increment commutes with a write to a
local. `Increment.preserves_read` shows that an
increment leaves the locals unchanged, and `Increment.preserves_wellFormed` and
`DecrementNonfinal.preserves_wellFormed` that both steps keep a state well formed.
`Runtime.Model` uses `Increment` as the increment of the runtime model, and
`Passes.CoalesceRC` uses the splitting and commutation lemmas.
-/

@[expose] public section

namespace CertiLean.Runtime

/--
Logical effect of `lean_inc_ref_n` on a live reference count.

The C runtime adds to positive single-threaded counts and subtracts from the
negative encoding of multi-threaded counts. Both operations increase the
logical number of references. Lean 4.37 stops counting where the 32-bit field
would leave its range, and this effect becomes `stuck` at the same points, for
amounts up to `LEAN_RC_INC_MAX` (`0x10000`, `lean.h:699`):

* `lean_internal_add_rc` adds a single-threaded count in unsigned arithmetic
  (`lean.h:408-422`), so a count reaching `2 ^ 31` wraps into
  `[INT_MIN, INT_MIN + LEAN_RC_INC_MAX)` (`lean.h:701-708`), inside the drop
  band;
* `lean_inc_ref_n` subtracts from a thread-shared word only while
  `lean_is_unstuck_mt` holds (`lean.h:678-680`, `:714-732`), so a count
  reaching `0x60000000` is stored at or below `LEAN_RC_STICKY_DROP`
  (`lean.h:672`), and later increments keep it in the band.

`uncounted` and `stuck` stay as they are. Amounts above `LEAN_RC_INC_MAX` go
to the exported `lean_inc_ref_huge_n`, which applies the whole amount or
freezes the object; `RefCount.Encodes.incRefN` relates this effect to the
inline path only.
-/
def RefCount.increment (references : RefCount) (count : Nat) : RefCount :=
  match references with
  | .uncounted => .uncounted
  | .singleThreaded current =>
      if current + count < 2 ^ 31 then .singleThreaded (current + count) else .stuck
  | .multiThreaded current =>
      if current + count < 0x60000000 then .multiThreaded (current + count) else .stuck
  | .stuck => .stuck

/-- An increment keeps a live count live. -/
theorem RefCount.increment_live
    (references : RefCount) (count : Nat)
    (hlive : references.Live) :
    (references.increment count).Live := by
  cases references with
  | uncounted =>
      trivial
  | singleThreaded current | multiThreaded current =>
      simp only [RefCount.increment]
      split
      · simp only [RefCount.Live] at hlive ⊢
        omega
      · trivial
  | stuck =>
      trivial

/-- Two increments are one increment by the sum: the saturation points are monotone. -/
@[simp]
theorem RefCount.increment_increment
    (references : RefCount) (first second : Nat) :
    (references.increment first).increment second =
      references.increment (first + second) := by
  cases references with
  | uncounted | stuck => rfl
  | singleThreaded current =>
      simp only [RefCount.increment]
      by_cases hfirst : current + first < 2 ^ 31
      · simp only [hfirst, ↓reduceIte, Nat.add_assoc]
      · have hsum : ¬ current + (first + second) < 2 ^ 31 := by omega
        simp only [hfirst, hsum, ↓reduceIte]
  | multiThreaded current =>
      simp only [RefCount.increment]
      by_cases hfirst : current + first < 0x60000000
      · simp only [hfirst, ↓reduceIte, Nat.add_assoc]
      · have hsum : ¬ current + (first + second) < 0x60000000 := by omega
        simp only [hfirst, hsum, ↓reduceIte]

/--
Logical effect of a decrement that does not release the object.

`none` denotes the final-reference case, which requires recursively releasing
owned children and is modeled separately. Uncounted objects ignore decrements,
and so do stuck ones: `lean_dec_ref` sends a word of the drop band to
`lean_dec_ref_cold` (`lean.h:741-747`), which returns at `lean_is_never_freed`
(`lean.h:686-689`).
-/
def RefCount.decrementNonfinal : RefCount → Option RefCount
  | .uncounted => some .uncounted
  | .stuck => some .stuck
  | .singleThreaded 0 => none
  | .singleThreaded 1 => none
  | .singleThreaded (current + 2) =>
      some (.singleThreaded (current + 1))
  | .multiThreaded 0 => none
  | .multiThreaded 1 => none
  | .multiThreaded (current + 2) =>
      some (.multiThreaded (current + 1))

/-- The count left by a non-final decrement that is not `none` is live. -/
theorem RefCount.decrementNonfinal_live
    (references next : RefCount)
    (hdecrement : references.decrementNonfinal = some next) :
    next.Live := by
  cases references with
  | uncounted =>
      simp [RefCount.decrementNonfinal] at hdecrement
      subst next
      trivial
  | singleThreaded current | multiThreaded current =>
      cases current with
      | zero =>
          simp [RefCount.decrementNonfinal] at hdecrement
      | succ current =>
          cases current with
          | zero =>
              simp [RefCount.decrementNonfinal] at hdecrement
          | succ current =>
              simp [RefCount.decrementNonfinal] at hdecrement
              subst next
              simp [RefCount.Live]
  | stuck =>
      simp [RefCount.decrementNonfinal] at hdecrement
      subst next
      trivial

/-- The object with reference count `references` in its header. -/
def HeapObject.withReferences
    (object : HeapObject) (references : RefCount) : HeapObject :=
  { object with header := { object.header with references } }

/-- Setting the count twice keeps only the second count. -/
@[simp]
theorem HeapObject.withReferences_withReferences
    (object : HeapObject) (first second : RefCount) :
    (object.withReferences first).withReferences second =
      object.withReferences second := by
  cases object
  rfl

/-- Giving a valid object a live count keeps it valid. -/
theorem HeapObject.withReferences_valid
    (object : HeapObject) (references : RefCount)
    (hobject : object.Valid limits)
    (hlive : references.Live) :
    (object.withReferences references).Valid limits := by
  unfold HeapObject.Valid at hobject ⊢
  exact ⟨hlive, hobject.2⟩

/-- The state with `object` stored at `address`; the locals and the allocation frontier
are unchanged. -/
def State.replaceObject
    (state : State) (address : Address) (object : HeapObject) : State :=
  { state with heap := state.heap.insert address object }

/-- Replacing a heap object leaves the locals unchanged. -/
@[simp]
theorem State.replaceObject_read
    (state : State) (address : Address) (object : HeapObject)
    (fvarId : Lean.FVarId) :
    (state.replaceObject address object).read fvarId =
      state.read fvarId := by
  rfl

/-- Of two replacements at the same address only the second remains. -/
@[simp]
theorem State.replaceObject_replaceObject
    (state : State) (address : Address) (first second : HeapObject) :
    (state.replaceObject address first).replaceObject address second =
      state.replaceObject address second := by
  have hheap :
      (state.heap.insert address first).insert address second =
        state.heap.insert address second := by
    funext candidate
    by_cases hcandidate : candidate = address <;>
      simp [Heap.insert, hcandidate]
  cases state
  simp_all [State.replaceObject]

/-- Replacing an existing object of a well-formed state by a valid object keeps the state
well formed. -/
theorem State.replaceObject_wellFormed
    (state : State) (address : Address)
    (previous replacement : HeapObject)
    (hstate : state.WellFormed limits)
    (hlookup : state.heap address = some previous)
    (hreplacement : replacement.Valid limits) :
    (state.replaceObject address replacement).WellFormed limits := by
  constructor
  · intro candidate object hcandidate
    by_cases haddress : candidate = address
    · subst candidate
      exact hstate.heapBelowNext address previous hlookup
    · apply hstate.heapBelowNext candidate object
      simpa [State.replaceObject, Heap.insert, haddress] using hcandidate
  · intro candidate object hcandidate
    by_cases haddress : candidate = address
    · subst candidate
      have heq : replacement = object :=
        Option.some.inj <| by
          simpa [State.replaceObject] using hcandidate
      exact heq ▸ hreplacement
    · apply hstate.validObjects candidate object
      simpa [State.replaceObject, Heap.insert, haddress] using hcandidate

/--
The increment operations selected by `LCNF.EmitC`.

A persistent flag suppresses emission. Checked increments ignore tagged
immediates, while unchecked `_ref` increments require a heap object.
-/
inductive Increment :
    Value → Nat → Bool → Bool → State → State → Prop where
  | persistent (value : Value) (count : Nat) (check : Bool) (state : State) :
      Increment value count check true state state
  | taggedChecked (payload count : Nat) (state : State) :
      Increment (.tagged payload) count true false state state
  | heap
      (hlookup : state.heap address = some object) :
      Increment (.heap address) count check false state
        (state.replaceObject address <|
          object.withReferences (object.header.references.increment count))

/-- Two increments of the same value with the same flags are one increment by the sum. -/
theorem Increment.combine
    (value : Value) (first second : Nat)
    (check persistentFlag : Bool) (state state' state'' : State)
    (hfirst :
      Increment value first check persistentFlag state state')
    (hsecond :
      Increment value second check persistentFlag state' state'') :
    Increment value (first + second) check persistentFlag state state'' := by
  cases hfirst <;> cases hsecond
  case persistent.persistent =>
    exact .persistent _ _ _ _
  case taggedChecked.taggedChecked =>
    exact .taggedChecked _ _ _
  case heap.heap object₁ address hlookup₁ object₂ hlookup₂ =>
    have hlookup₂' :
        some
            (object₁.withReferences
              (object₁.header.references.increment first)) =
          some object₂ := by
      simpa [State.replaceObject] using hlookup₂
    have hobject :
        object₂ =
          object₁.withReferences
            (object₁.header.references.increment first) :=
      (Option.some.inj hlookup₂').symm
    subst object₂
    simpa [HeapObject.withReferences] using
      (Increment.heap
        (count := first + second)
        (check := check)
        hlookup₁)

/-- An increment by `first + second` splits into an increment by `first` followed by one
by `second`, with the same value and flags. -/
theorem Increment.split
    (value : Value) (first second : Nat)
    (check persistentFlag : Bool) (state state'' : State)
    (hcombined :
      Increment value (first + second) check persistentFlag state state'') :
    ∃ state',
      Increment value first check persistentFlag state state' ∧
      Increment value second check persistentFlag state' state'' := by
  cases hcombined with
  | persistent =>
      exact ⟨state, .persistent _ _ _ _, .persistent _ _ _ _⟩
  | taggedChecked =>
      exact ⟨state, .taggedChecked _ _ _, .taggedChecked _ _ _⟩
  | @heap object address _ _ _ hlookup =>
      let middle :=
        state.replaceObject address <|
          object.withReferences
            (object.header.references.increment first)
      refine ⟨middle, .heap hlookup, ?_⟩
      have hmiddle :
          middle.heap address =
            some
              (object.withReferences
                (object.header.references.increment first)) := by
        simp [middle, State.replaceObject]
      simpa [middle, HeapObject.withReferences] using
        (Increment.heap
          (count := second)
          (check := check)
          hmiddle)

/-- An increment leaves the locals unchanged. -/
theorem Increment.preserves_read
    (value : Value) (count : Nat)
    (check persistentFlag : Bool) (state state' : State)
    (hstep :
      Increment value count check persistentFlag state state')
    (fvarId : Lean.FVarId) :
    state'.read fvarId = state.read fvarId := by
  cases hstep <;> rfl

/-- Writing a local leaves the heap unchanged. -/
@[simp]
theorem State.write_heap
    (state : State) (fvarId : Lean.FVarId) (value : Value) :
    (state.write fvarId value).heap = state.heap := by
  rfl

/-- Writing a local commutes with replacing a heap object. -/
@[simp]
theorem State.write_replaceObject
    (state : State) (fvarId : Lean.FVarId) (value : Value)
    (address : Address) (object : HeapObject) :
    (state.write fvarId value).replaceObject address object =
      (state.replaceObject address object).write fvarId value := by
  rfl

/--
Incrementing a heap value and writing an unrelated local-state component
commute exactly.

The statement does not require the local identifiers to differ because the
increment relation receives the already evaluated runtime value.
-/
theorem Increment.after_write_iff
    (incremented : Value) (count : Nat)
    (check persistent : Bool)
    (state final : State) (fvarId : Lean.FVarId) (written : Value) :
    Increment incremented count check persistent
        (state.write fvarId written) final ↔
      ∃ middle,
        Increment incremented count check persistent state middle ∧
          final = middle.write fvarId written := by
  constructor
  · intro hincrement
    cases hincrement with
    | persistent =>
        exact ⟨state, .persistent _ _ _ _, rfl⟩
    | taggedChecked =>
        exact ⟨state, .taggedChecked _ _ _, rfl⟩
    | @heap object address _ _ _ hlookup =>
        refine ⟨state.replaceObject address
          (object.withReferences
            (object.header.references.increment count)),
          .heap hlookup, ?_⟩
        rfl
  · rintro ⟨middle, hincrement, rfl⟩
    cases hincrement with
    | persistent =>
        exact .persistent _ _ _ _
    | taggedChecked =>
        exact .taggedChecked _ _ _
    | @heap object address _ _ _ hlookup =>
        simpa using
          (Increment.heap
            (count := count)
            (check := check)
            (state := state.write fvarId written)
            hlookup)

/-- An increment preserves `State.WellFormed`. -/
theorem Increment.preserves_wellFormed
    (value : Value) (count : Nat) (check persistent : Bool)
    (state state' : State)
    (hstep : Increment value count check persistent state state')
    (hstate : state.WellFormed limits) :
    state'.WellFormed limits := by
  cases hstep with
  | persistent | taggedChecked =>
      exact hstate
  | heap hlookup =>
      apply State.replaceObject_wellFormed
        (hstate := hstate)
        (hlookup := hlookup)
      apply HeapObject.withReferences_valid
      · exact hstate.validObjects _ _ hlookup
      · exact RefCount.increment_live _ _ (hstate.validObjects _ _ hlookup).1

/--
A non-final decrement selected by `LCNF.EmitC`.

The known-layout argument affects only final release, so it is carried here but
does not alter the non-final transition.
-/
inductive DecrementNonfinal :
    Value → Bool → Bool → Option Nat → State → State → Prop where
  | persistent
      (value : Value) (check : Bool) (knownObjects : Option Nat)
      (state : State) :
      DecrementNonfinal value check true knownObjects state state
  | taggedChecked
      (payload : Nat) (knownObjects : Option Nat) (state : State) :
      DecrementNonfinal (.tagged payload) true false knownObjects state state
  | heap
      (hlookup : state.heap address = some object)
      (hdecrement :
        object.header.references.decrementNonfinal = some references) :
      DecrementNonfinal (.heap address) check false knownObjects state
        (state.replaceObject address <| object.withReferences references)

/-- A non-final decrement preserves `State.WellFormed`. -/
theorem DecrementNonfinal.preserves_wellFormed
    (value : Value) (check persistent : Bool)
    (knownObjects : Option Nat) (state state' : State)
    (hstep :
      DecrementNonfinal value check persistent knownObjects state state')
    (hstate : state.WellFormed limits) :
    state'.WellFormed limits := by
  cases hstep with
  | persistent | taggedChecked =>
      exact hstate
  | heap hlookup hdecrement =>
      apply State.replaceObject_wellFormed
        (hstate := hstate)
        (hlookup := hlookup)
      apply HeapObject.withReferences_valid
      · exact hstate.validObjects _ _ hlookup
      · exact RefCount.decrementNonfinal_live _ _ hdecrement

end CertiLean.Runtime
