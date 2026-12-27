/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.Encoding
public import CertiLean.Runtime.RefCount.Headroom
public import CertiLean.Runtime.RefCount.Share
public import CertiLean.Source.Claim.Answer
public import CertiLean.Source.Claim.RefCall

/-!
# What other threads change

The threads of a Lean program have objects in common, and each such object is persistent or has a
thread-shared count (`lean_mark_mt`, Lean 4.37.0 object.cpp:680-742). `Change` lists what another thread can
do to the heap that the calling thread sees, one constructor for each kind of write in the C sources:

| change | C code |
|---|---|
| `count`: the count word of a shared object gets another negative value | `lean_inc`, `lean_dec` (lean.h) |
| `free`: a shared object is freed | the last `lean_dec` |
| `make`: the new objects of a tree of data, all shared | an allocation, then `lean_mark_mt` |
| `cell`: a new thunk, reference or finished task, shared | the same |
| `finish`: a task gets its value | `resolve_core`, object.cpp:948-957 |
| `write`: a reference gets another value, or none for a moment | `lean_st_ref_*`, io.cpp:1525-1601 |
| `force`: a thunk loses its closure and gets its value | `lean_thunk_get_core`, object.cpp:548-571 |

No other word of a shared object changes: a thread writes into an object in place only when the count is
that of one reference of one thread (`lean_is_exclusive`). The C++ object behind a lock or a condition
variable is not in the heap of the model.

`Change.Step` is the step of a change and `Change.Run` the one of a list of changes. A list is any
interleaving of the steps of any number of threads. Nothing is said about which changes occur: a count may
drop below the references that the calling thread holds, and an object that it still needs may be freed.
Such a run has no counterpart in the C program, and the calling thread gets stuck in it. So the steps are
an over-approximation, and a statement about every `Change.Run` covers every real one.

`Beside others own` is a call beside other threads. It is one of the interleavings `others`, and in each of them the
step `own` of the calling thread has changes before it and after it (`Interleaving`). The source step of a call
(`CallFamily.Step`) has this form, and the contract of its C function (`Contract.Entry.beside`) has one part for each
of these interleavings. So the source and the C code see the same one. Which interleavings can occur depends on the
heap, the arguments and the answer. For example, `connect` returns a promise that the event loop has too, and no such
promise when it fails (uv/tcp.cpp:112-132).

**Limits.** Another thread makes data (`Answer`: constructors, arrays, strings, numbers, byte arrays, external
objects, tasks and promises) and cells (`CellKind`), and no closure. A persistent reference, thunk or task does
not change.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- The logical count of the count word `rc` of an object that threads share: the number of references, or
`stuck` from `LEAN_RC_STICKY_DROP` on (lean.h:672). -/
def RefCount.ofShared (rc : Int32) : RefCount :=
  if RcModel.isDropStopped rc then .stuck else .multiThreaded (-rc.toInt).toNat

/-- Above the drop band the word `rc` is a number of references that is not frozen. -/
private theorem RefCount.above {rc : Int32} (live : ¬ RcModel.isDropStopped rc = true) :
    ¬ rc.toInt ≤ -0x60000000 :=
  fun low => live ((RcModel.isDropStopped_iff rc).mpr low)

theorem RefCount.ofShared_encodes {rc : Int32} (shared : rc.toInt < 0) : (ofShared rc).Encodes rc := by
  unfold ofShared
  split
  next frozen => exact frozen
  next live =>
    have := above live
    exact ⟨by omega, by omega, by omega⟩

/-- The count is one of those for which the counts of a counted body have room. -/
theorem RefCount.ofShared_fits {rc : Int32} : (ofShared rc).IncrementFits 0 := by
  unfold ofShared
  split
  next => trivial
  next live =>
    have := above live
    show (-rc.toInt).toNat + 0 < 0x60000000
    omega

/-- A word of the drop band stands for a stuck count. -/
theorem RefCount.ofShared_stuck {rc : Int32} (frozen : RcModel.isDropStopped rc = true) :
    ofShared rc = .stuck :=
  ite_eq_left frozen

/-- The count of an object that threads share: atomic, or frozen. -/
def RefCount.Atomic : RefCount → Prop
  | .multiThreaded _ | .stuck => True
  | _ => False

theorem RefCount.ofShared_atomic (rc : Int32) : (ofShared rc).Atomic := by
  unfold ofShared
  split <;> trivial

theorem RefCount.Atomic.ne_uncounted {references : RefCount} (shared : references.Atomic) :
    references ≠ .uncounted := by
  rintro rfl
  exact shared

end CertiLean.Runtime

namespace CertiLean.Source.Model

open CertiLean.Runtime

/-- **A value that another thread can have**: an immediate object, or an object that is persistent or has a
thread-shared count. -/
def Common (s : State) : Value → Prop
  | .tagged n => n < smallNatBound RuntimeLimits.lean64
  | .heap a => ∃ o, s.heap a = some o ∧ ∀ n, o.header.references ≠ .singleThreaded n
  | .scalar _ => False

theorem Common.isObject {s : State} {v : Value} (common : Common s v) : v.IsObject := by
  cases v with
  | scalar => exact common
  | _ => trivial

/-- One change by another thread. An address names the object that changes. -/
inductive Change where
  /-- The count word of the object becomes `word`. -/
  | count (object : Address) (word : Int32)
  /-- The object is freed. -/
  | free (object : Address)
  /-- The objects of `tree` enter the heap from the address `start` on. `parts` are the objects of the
  heap that the tree refers to. -/
  | make (start : Address) (tree : Answer) (parts : List Value)
  /-- A new cell with the value enters the heap at the address `start`. -/
  | cell (start : Address) (kind : CellKind) (value : Value)
  /-- The task gets the value. -/
  | finish (task : Address) (value : Value)
  /-- The reference gets the value, or none. -/
  | write (ref : Address) (value : Option Value)
  /-- The thunk has no closure any more, and it has the value if there is one. -/
  | force (thunk : Address) (value : Option Value)

namespace Change

/-- The values that the change stores in the heap. -/
def stores : Change → List Value
  | .count .. | .free _ => []
  | .make _ _ parts => parts
  | .cell _ _ value | .finish _ value => [value]
  | .write _ value | .force _ value => value.toList

/-- **The step of a change.** Every value that it stores is one that another thread can have. An object that
gets a value is one with a thread-shared count that is not frozen. -/
inductive Step : Change → State → State → Prop
  /-- A frozen count stays frozen. -/
  | count {s : State} {a : Address} {o : HeapObject} {rc : Int32} (found : s.heap a = some o)
      (shared : o.header.references.Atomic) (negative : rc.toInt < 0)
      (frozen : o.header.references = .stuck → RcModel.isDropStopped rc = true) :
      Step (.count a rc) s (s.replaceObject a (o.withReferences (.ofShared rc)))
  | free {s : State} {a : Address} {o : HeapObject} {n : Nat} (found : s.heap a = some o)
      (shared : o.header.references = .multiThreaded n) : Step (.free a) s (s.eraseObject a)
  | make {s t : State} {x : Answer} {args : List Value} (fits : x.Fits)
      (common : ∀ v ∈ args, Common s v) (shares : Shares (x.run args s).2 (x.run args s).1 t) :
      Step (.make s.next x args) s t
  | cell {s t : State} {k : CellKind} {v : Value} (common : Common s v)
      (shares : Shares (.heap s.next) (s.allocate (k.object v)).1 t) : Step (.cell s.next k v) s t
  | finish {s : State} {a : Address} {o : HeapObject} {n : Nat} {state : TaskState} {v : Value}
      (found : s.heap a = some o) (shared : o.header.references = .multiThreaded n)
      (payload : o.payload = .task state) (waits : ∀ w, state ≠ .finished w) (common : Common s v) :
      Step (.finish a v) s (s.replaceObject a { o with payload := .task (.finished v) })
  | write {s : State} {a : Address} {o : HeapObject} {n : Nat} {old new : Option Value}
      (found : s.heap a = some o) (shared : o.header.references = .multiThreaded n)
      (payload : o.payload = .ref old) (common : ∀ v, new = some v → Common s v) :
      Step (.write a new) s (s.replaceObject a { o with payload := .ref new })
  | force {s : State} {a : Address} {o : HeapObject} {n : Nat} {closure new : Option Value}
      (found : s.heap a = some o) (shared : o.header.references = .multiThreaded n)
      (payload : o.payload = .thunk none closure) (common : ∀ v, new = some v → Common s v) :
      Step (.force a new) s (s.replaceObject a { o with payload := .thunk new none })

/-- **One change after the other**, where `step` is the step of a change. With `Change.Step` it is an interleaving
of the steps of the other threads on the heap of the source, and with `Contract.Moves` the same interleaving
on the memory of C. -/
inductive Run {σ : Type} (step : Change → σ → σ → Prop) : List Change → σ → σ → Prop
  | nil {s : σ} : Run step [] s s
  | cons {c : Change} {cs : List Change} {s u t : σ} (first : step c s u) (rest : Run step cs u t) :
      Run step (c :: cs) s t

/-- What a single change keeps, a list of changes keeps. -/
theorem Run.keeps {σ : Type} {step : Change → σ → σ → Prop} {kept : σ → σ → Prop}
    (refl : ∀ s, kept s s) (trans : ∀ {s u t}, kept s u → kept u t → kept s t)
    (one : ∀ {c s t}, step c s t → kept s t) {cs : List Change} {s t : σ} (run : Run step cs s t) :
    kept s t := by
  induction run with
  | nil => exact refl _
  | cons first _ rest => exact trans (one first) rest

/-- No change leaves the state as it is. -/
theorem Run.eq_of_nil {σ : Type} {step : Change → σ → σ → Prop} {s t : σ} (run : Run step [] s t) : s = t := by
  cases run
  rfl

end Change

/-! ## A call beside other threads -/

/-- The source steps of a call: its arguments, the heap before and after it, and its result. -/
abbrev CallStep := List Value → State → State → Value → Prop

/-- **What happens at a call beside other threads**: their changes `before` on the heap `first`, the step of the calling
thread from `entered` to `left` with its result, and their changes `after` up to the heap `last`. -/
structure Interleaving where
  arguments : List Value
  before : List Change
  after : List Change
  first : State
  entered : State
  left : State
  last : State
  result : Value

namespace Interleaving

/-- The changes are steps of other threads, and the step of the calling thread is one of `own`. -/
structure Runs (x : Interleaving) (own : CallStep) : Prop where
  enters : Change.Run Change.Step x.before x.first x.entered
  step : own x.arguments x.entered x.left x.result
  leaves : Change.Run Change.Step x.after x.left x.last

/-- No other thread changes anything. -/
def Alone (x : Interleaving) : Prop := x.before = [] ∧ x.after = []

variable {x : Interleaving} {own : CallStep}

/-- Without a change the call is the step of the calling thread. -/
theorem Runs.of_alone (runs : x.Runs own) (alone : x.Alone) : own x.arguments x.first x.last x.result := by
  have enters := runs.enters
  have leaves := runs.leaves
  rw [alone.1] at enters
  rw [alone.2] at leaves
  rw [enters.eq_of_nil, ← leaves.eq_of_nil]
  exact runs.step

end Interleaving

/-- **A call beside other threads**: one of the interleavings `others`, where `own` has the steps of the calling
thread. A call that waits for another thread has a step because of the changes before `own`, and what a call starts can
act in the changes after it. Where `others` has no interleaving there is no step, also not that of the calling thread
alone. -/
def Beside (others : Interleaving → Prop) (own : CallStep) : CallStep := fun arguments s t r =>
  ∃ x : Interleaving, others x ∧ x.Runs own ∧ x.arguments = arguments ∧ x.first = s ∧ x.last = t ∧ x.result = r

section Beside

variable {others : Interleaving → Prop} {own : CallStep} {arguments : List Value} {s t : State} {r : Value}

/-- Where the calling thread can be alone, a call has its steps. -/
theorem Beside.of_own (alone : ∀ x : Interleaving, x.Alone → others x) (step : own arguments s t r) :
    Beside others own arguments s t r :=
  ⟨⟨arguments, [], [], s, s, t, t, r⟩, alone _ ⟨rfl, rfl⟩, ⟨.nil, step, .nil⟩, rfl, rfl, rfl, rfl⟩

/-- Where the calling thread is alone, a call has its steps and no others. -/
theorem beside_iff_own (alone : ∀ x : Interleaving, others x ↔ x.Alone) :
    Beside others own arguments s t r ↔ own arguments s t r := by
  refine ⟨?_, .of_own fun x => (alone x).mpr⟩
  rintro ⟨x, given, runs, rfl, rfl, rfl, rfl⟩
  exact runs.of_alone ((alone x).mp given)

end Beside

end CertiLean.Source.Model
