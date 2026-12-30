/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.Others

/-! # Foreign calls that only allocate their answer

A call of the operating system, of a lock or of the event loop computes nothing that Lean defines.
`ForeignCall` is a row of a table of such functions: the Lean constant, the C function, how it takes
each parameter, and the shape of its declared result. `ForeignCall.Step` is the source step of a row:

* the arguments have their declared types in the heap (`ForeignCall.Reads`);
* the answer is a tree of the result type (`Shape.Has`), narrowed where the C text says more
  (`ForeignCall.Narrow`), and one that the runtime can give (`ForeignAnswers.has`, a parameter);
* each argument that the answer shares gets one more reference, and each owned argument that the
  function releases is released;
* an argument that goes to a new task or to the event loop gets thread-shared counts, with all that it
  reaches (`ShareRun`), and keeps its reference, which now belongs to another thread;
* everything else that the call does to the heap is the allocation of the answer.

So the step keeps every object that the caller holds. The contract of the C function is the same
relation on C memory. A function belongs in a table only if its C text has these effects.

**The answers of the runtime are a parameter.** The declared type of a function has more objects than the
function can return: `IO.getRandomBytes 0` never answers one byte. So no text here says that an answer of
the type occurs. A step has the answers of `gives : ForeignAnswers`, the contract has the same ones, and a
claim holds for every `gives`. For a given runtime take any relation whose answers it can give
(`Contract.CanGive`). `Contract.ownAnswers` is the largest one.
-/

@[expose] public section

namespace CertiLean.Source.Model

open CertiLean.Runtime

/-- How the C function takes one parameter of the Lean signature. -/
inductive ForeignParam where
  /-- A type, a proof or the world, which the C call leaves out. -/
  | erased
  /-- An unboxed scalar of the kind under the bound of its type. -/
  | scalar (kind : ScalarKind) (count : Nat)
  /-- A borrowed object of the shape, which the function reads. -/
  | borrowed (shape : Shape)
  /-- An object of the shape, which the function reads and then releases. -/
  | owned (shape : Shape)
  /-- A borrowed external object: a file, a lock or a handle of the event loop. The runtime gives a
  new object of the type an atomic count when `shared`. -/
  | handle (shared : Bool)
  /-- An object of any type that the function gives to a new task: `lean_mark_mt` makes its count and
  those of all objects that it reaches thread-shared (`alloc_task`, object.cpp:1190), and the task takes
  over the reference. -/
  | given
  /-- An object of the shape that the function reads and takes over. A call gives it to the event loop as to a new
  task, or releases it, and what the function reads says which of the two (`Reads`). -/
  | sent (shape : Shape)
  /-- A borrowed task. The function reads whether the task has its value. -/
  | task
  /-- A borrowed recursive value. Each constructor has an object count and a byte count.
  A read supplies the finite shape of the actual tree, at arbitrary depth. -/
  | borrowedData (layouts : List (Nat × Nat))

namespace ForeignParam

/-- The C call has no argument for the parameter. -/
def isErased : ForeignParam → Bool
  | .erased => true
  | _ => false

/-- The function releases the argument in some of its calls. -/
def isOwned : ForeignParam → Bool
  | .owned _ | .sent _ => true
  | _ => false

/-- The function takes an external object. -/
def isHandle : ForeignParam → Bool
  | .handle _ => true
  | _ => false

/-- The function gives the argument to another thread in some of its calls: to a new task or to the event loop. -/
def isGiven : ForeignParam → Bool
  | .given | .sent _ => true
  | _ => false

/-- A call that reads `x` at the parameter releases the argument. -/
def releases (x : Answer) : ForeignParam → Bool
  | .owned _ => true
  | .sent _ => (x matches .node 0 ..)
  | _ => false

/-- A call that reads `x` at the parameter gives the argument to another thread. -/
def gives (x : Answer) : ForeignParam → Bool
  | .given => true
  | .sent _ => (x matches .node 1 ..)
  | _ => false

theorem isOwned_of_releases {p : ForeignParam} {x : Answer} (on : p.releases x = true) : p.isOwned = true := by
  cases p <;> first | rfl | cases on

theorem isGiven_of_gives {p : ForeignParam} {x : Answer} (on : p.gives x = true) : p.isGiven = true := by
  cases p <;> first | rfl | cases on

/-- The function reads the state of a task at the parameter: of one that it borrows, or of one that a new task
waits for. -/
def readsTask : ForeignParam → Bool
  | .given | .task => true
  | _ => false

/-- Some part of the shape that the function reads at the parameter has the property `p`. -/
def any (p : Shape → Bool) : ForeignParam → Bool
  | .borrowed shape | .owned shape | .sent shape => shape.any p
  | .borrowedData _ => true
  | _ => false

/-- Check a recursive root against its compiled layout. A constructor with no
fields is an immediate, even in an inductive type with other constructors.
The answer relation can restrict the trees accepted beneath this root. -/
def hasLayout (layouts : List (Nat × Nat)) : Answer → Bool
  | .tagged tag => layouts[tag]? == some (0, 0)
  | .node tag children area => (!children.isEmpty || !area.isEmpty) &&
      layouts[tag]? == some (children.length, area.length)
  | _ => false

/-- The answer may share the argument, a string. -/
def isText : ForeignParam → Bool
  | .borrowed .text | .owned .text => true
  | _ => false

/-- The value is a task with a count that has no value yet. -/
def Waits (s : State) (v : Value) : Prop :=
  ∃ a o state, v = .heap a ∧ s.heap a = some o ∧ (∃ n, o.header.references.count? = some n) ∧
    o.payload = .task state ∧ ∀ w, state ≠ .finished w

/-- The argument `v` has the type of the parameter in the heap of `s`, and `x` is what the function
reads there. Of an external object it is the class: a relation of the answers can tell a lock from an
object that is no lock, and not one lock from another. What the function finds behind the pointer to
the C++ object is no part of the model, so an answer at one lock in some state is an answer at every
lock. Of an object that goes to a new task it is nothing (`.tagged 0`), or that it is a task without a
value (`.tagged 1`, `Waits`). A relation of the answers needs the second for a call with `sync := true`: when
the task that it takes over has its value, the C code runs the closure inside the call, and a call
that returns a task without a value is one for a task that waits. Of a borrowed task it is whether the
task has its value: `.tagged 2` when it has, the answer of `IO.getTaskState` then, and else `.tagged 0`.

An object that the function releases or gives to the event loop is in a constructor with the tag 0 or 1. The tag says
what the call does with it: 0 when it releases the object. So a relation of the answers can tell the two kinds of calls
apart. `send` at an empty array always releases it (uv/tcp.cpp:140). -/
def Reads (s : State) : ForeignParam → Value → Answer → Prop
  | .erased, _, _ => False
  | .scalar kind count, v, x => ∃ n < count, v = .scalar (kind.of n) ∧ x = .scalar (kind.of n)
  | .borrowed shape, v, x | .owned shape, v, x => shape.Has [] x ∧ x.At s v
  | .borrowedData layouts, v, x => hasLayout layouts x = true ∧
      (∃ shape : Shape, shape.Has [] x) ∧ x.At s v
  | .handle shared, v, x => ∃ a o cls data, v = .heap a ∧ s.heap a = some o ∧
      o.header.tag = SpecialTag.external.encode ∧ o.payload = .external cls data ∧
      x = .external cls shared
  | .given, v, x => v.IsObject ∧ (x = .tagged 0 ∨ x = .tagged 1 ∧ Waits s v)
  | .sent shape, v, x => ∃ y, (x = .node 0 [y] [] ∨ x = .node 1 [y] []) ∧ shape.Has [] y ∧ y.At s v
  | .task, v, x => ∃ a o state, v = .heap a ∧ s.heap a = some o ∧ (∃ n, o.header.references.count? = some n) ∧
      o.payload = .task state ∧ x = .tagged (match state with | .finished _ => 2 | _ => 0)

end ForeignParam

/-- One foreign function: its Lean constant, its C name, its parameters and its result. -/
structure ForeignCall where
  name : Lean.Name
  symbol : String
  params : List ForeignParam
  result : Shape

/-- **The answers of the foreign calls, and what other threads do around a call.** Every claim about foreign calls
holds for each such pair, and nothing is asked of it. So it can be the one of the real runtime: the answers that its
functions return, with none for a lock call at an object that is no lock.

An answer does not depend on the memory or on earlier calls. So an answer of `has` is one for every memory
where the arguments spell the inputs.

The second part is about the other threads of the program. It holds for the calls at which these act
(`CallFamily.concurrent`): the calls on a promise or on a reference, and those that start a task or return a
promise. A claim holds for each choice, so for every set of interleavings at these calls. A run of the source that a
claim covers has one of `others` at each such call. So with none at a function, the claim says nothing about a run that
calls it, and asks nothing of the runtime there. -/
structure ForeignAnswers where
  /-- A call of the function that reads the inputs can have the answer, in some state of the operating system
  and of the objects behind the handles. The source step of the call chooses among these answers. -/
  has : ForeignCall → List Answer → Answer → Prop
  /-- What can happen at a call of the C function with this name, beside the other threads. The calling thread is alone
  there when it has the interleavings without a change (`Interleaving.Alone`). Some functions of the event loop have no
  such call: the loop has a reference to the object that they return. -/
  others : String → Interleaving → Prop

/-- No answer, and the calling thread is alone. -/
def ForeignAnswers.none : ForeignAnswers :=
  ⟨fun _ _ _ => False, fun _ => Interleaving.Alone⟩

/-- The same answers, and the calling thread is alone. -/
def ForeignAnswers.alone (gives : ForeignAnswers) : ForeignAnswers :=
  { gives with others := fun _ => Interleaving.Alone }

/-- The same answers at the calls at which no other thread acts, and no call of the functions at which they do. -/
def ForeignAnswers.apart (gives : ForeignAnswers) : ForeignAnswers :=
  { gives with others := fun _ _ => False }

/-- **A value that other threads store** at some call. The value of a new object of theirs is one too. -/
def ForeignAnswers.Stores (gives : ForeignAnswers) (v : Value) : Prop :=
  ∃ symbol x, gives.others symbol x ∧ ∃ c, (c ∈ x.before ∨ c ∈ x.after) ∧ v ∈ c.stores

/-- No other thread stores a value when the calling thread is alone in every interleaving of `gives`
(`Interleaving.Alone`), as in `ForeignAnswers.none`. This is no fact about every `gives`: with other interleavings other
threads can store values. -/
theorem ForeignAnswers.not_stores {gives : ForeignAnswers} {v : Value}
    (still : ∀ {symbol x}, gives.others symbol x → x.Alone) : ¬ gives.Stores v := by
  rintro ⟨_, x, given, c, inside, _⟩
  have ⟨before, after⟩ := still given
  rw [before, after] at inside
  exact inside.elim List.not_mem_nil List.not_mem_nil

namespace ForeignCall

/-- The parameters that the C call leaves out. -/
def dropped (c : ForeignCall) : List Bool := c.params.map ForeignParam.isErased

/-- The parameters that the C call has. -/
def visible (c : ForeignCall) : List ForeignParam := c.params.filter fun p => !p.isErased

/-- The function reads a part with the property `p`. -/
def reads (c : ForeignCall) (p : Shape → Bool) : Bool := c.visible.any (·.any p)

/-- The arguments that the answer may share, by their position in the C call. -/
def strings (c : ForeignCall) : List Nat :=
  (List.range c.visible.length).filter fun i => (c.visible[i]?).any ForeignParam.isText

/-- The arguments `vs` of the Lean call are those of the C call `args` with the erased ones between
them, and the function reads `inputs` there. -/
def Reads (s : State) : List ForeignParam → List Value → List Value → List Answer → Prop
  | [], vs, args, inputs => vs = [] ∧ args = [] ∧ inputs = []
  | p :: ps, vs, args, inputs => ∃ v rest, vs = v :: rest ∧
      if p.isErased then Reads s ps rest args inputs else
        ∃ args' x inputs', args = v :: args' ∧ inputs = x :: inputs' ∧ p.Reads s v x ∧
          Reads s ps rest args' inputs'

/-- The arguments of a C call at those of the parameters `ps` that have the property `p` with what the function reads
there, one of `inputs`. -/
def takes {α : Type} (p : Answer → ForeignParam → Bool) (ps : List ForeignParam) (inputs : List Answer)
    (args : List α) : List α :=
  ((ps.zip inputs).zip args).filterMap fun (q, v) => if p q.2 q.1 then some v else none

/-- A call takes no argument with the property `p` when no parameter can have it. -/
theorem takes_eq_nil {α : Type} {p : Answer → ForeignParam → Bool} {may : ForeignParam → Bool}
    {ps : List ForeignParam} (only : ∀ x q, p x q = true → may q = true) (never : ps.any may = false)
    (inputs : List Answer) (args : List α) : takes p ps inputs args = [] := by
  rw [takes, List.filterMap_eq_nil_iff]
  rintro ⟨⟨q, x⟩, v⟩ member
  have off : ¬ p x q = true := fun on =>
    List.any_eq_false.mp never q (List.of_mem_zip (List.of_mem_zip member).1).1 (only x q on)
  simp only [ite_eq_right off]

/-- The arguments of the C call that the function releases, when it reads `inputs`. -/
def released {α : Type} (c : ForeignCall) (inputs : List Answer) (args : List α) : List α :=
  takes ForeignParam.releases c.visible inputs args

/-- The arguments of the C call that the function gives to a new task or to the event loop, when it reads `inputs`. -/
def given {α : Type} (c : ForeignCall) (inputs : List Answer) (args : List α) : List α :=
  takes ForeignParam.gives c.visible inputs args

/-- Without an owned parameter a call releases nothing. -/
theorem released_eq_nil {α : Type} {c : ForeignCall} (never : c.visible.any ForeignParam.isOwned = false)
    (inputs : List Answer) (args : List α) : c.released inputs args = [] :=
  takes_eq_nil (p := ForeignParam.releases) (may := ForeignParam.isOwned) (fun _ _ => ForeignParam.isOwned_of_releases)
    never inputs args

/-- Without a parameter for another thread a call gives nothing away. -/
theorem given_eq_nil {α : Type} {c : ForeignCall} (never : c.visible.any ForeignParam.isGiven = false)
    (inputs : List Answer) (args : List α) : c.given inputs args = [] :=
  takes_eq_nil (p := ForeignParam.gives) (may := ForeignParam.isGiven) (fun _ _ => ForeignParam.isGiven_of_gives)
    never inputs args

/-- One release after the other. -/
def Releases : List Value → State → State → Prop
  | [], s, t => t = s
  | v :: vs, s, t => ∃ u, SynchronousRelease [v] s [] u ∧ Releases vs u t

/-- **The step of a foreign call**, with the answers `allowed` on what the function reads. The counts change
in the order of the C text: the references of the answer, the releases, then what another thread takes over.
`lean_mark_mt` visits the objects in another order when a function gives two arguments to a task, and the
counts after it are the same: each object that it reaches is marked once. -/
def StepWith (c : ForeignCall) (allowed : List Answer → Answer → Prop) (vs : List Value)
    (s t : State) (r : Value) : Prop :=
  ∃ args inputs x u v g, Reads s c.params vs args inputs ∧ c.result.Has c.strings x ∧
    allowed inputs x ∧ x.Fits ∧ Increments (x.kept.map (args.getD · (.tagged 0))) s u ∧
    Releases (c.released inputs args) u v ∧ ShareRun v (c.given inputs args) g ∧ x.run args g = (t, r)

/-- An argument at the place of a string is an object. -/
theorem Reads.isObject {s : State} : ∀ {ps : List ForeignParam} {vs args : List Value}
    {inputs : List Answer}, Reads s ps vs args inputs → ∀ i,
      ((ps.filter fun p => !p.isErased)[i]?).any ForeignParam.isText = true →
      (args.getD i (.tagged 0)).IsObject
  | [], _, _, _, _, _, on => by simp at on
  | p :: ps, _, _, _, ⟨_, _, _, more⟩, i, on => by
    cases erased : p.isErased
    · rw [erased] at more
      obtain ⟨_, _, _, rfl, _, one, more⟩ := more
      rw [List.filter_cons_of_pos (by rw [erased]; rfl)] at on
      cases i with
      | zero =>
        have text : ∀ {v : Value} {x : Answer}, Shape.Has [] .text x → x.At s v → v.IsObject := by
          rintro _ _ (⟨_, rfl⟩ | ⟨_, member, _⟩) held
          · obtain ⟨_, _, _, _, _, rfl, -⟩ := held
            trivial
          · cases member
        have place : p = .borrowed .text ∨ p = .owned .text := by
          have on : p.isText = true := on
          unfold ForeignParam.isText at on
          split at on
          · exact .inl rfl
          · exact .inr rfl
          · cases on
        rcases place with rfl | rfl <;> exact text one.1 one.2
      | succ i => exact Reads.isObject more i on
    · rw [erased] at more
      rw [List.filter_cons_of_neg (by rw [erased]; decide)] at on
      exact Reads.isObject more i on

/-- **The result of a call is an object** when no alternative of the declared type is a scalar. -/
theorem StepWith.isObject {c : ForeignCall} {allowed : List Answer → Answer → Prop} {vs : List Value}
    {s t : State} {r : Value} (step : c.StepWith allowed vs s t r) (boxed : c.result.boxed = true) :
    r.IsObject := by
  obtain ⟨args, inputs, x, _, _, g, reads, has, _, _, _, _, _, eq⟩ := step
  have object := x.run_isObject (s := g)
    (fun i inside => reads.isObject i (List.mem_filter.mp (has.shared i inside)).2) (has.boxed boxed)
  rwa [eq] at object

/-- The result of a call is a scalar of the declared kind. -/
theorem StepWith.isScalar {c : ForeignCall} {allowed : List Answer → Answer → Prop} {vs : List Value}
    {s t : State} {r : Value} (step : c.StepWith allowed vs s t r) {kind : ScalarKind} {count : Nat}
    (scalar : c.result = .scalar kind count) : ∃ n, r = .scalar (kind.of n) := by
  obtain ⟨_, _, x, _, _, _, _, has, _, _, _, _, _, eq⟩ := step
  rw [scalar] at has
  obtain ⟨n, _, rfl⟩ := has
  exact ⟨n, (congrArg Prod.snd eq).symm⟩

end ForeignCall

end CertiLean.Source.Model
