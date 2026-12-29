/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Built.Graph
import CertiLeanCertify.Claim

namespace CertiLeanTest.Certify.OpaqueGraph

open Lean CertiLean.EndToEnd CertiLeanCertify
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime

/-- Every old graph remains in the caller domain. A finished task can point
back to one of its objects, and the next object can share that task. Both have any count that a count word
holds. -/
theorem taskAndPromise {codes : Name → Value} {start s : CertiLean.Runtime.State}
    (graph : HeapGraph codes start s) {v} (value : GraphValue s v) {task promise : CertiLean.Runtime.RefCount}
    (first : CountHeld task) (second : CountHeld promise) :
    HeapGraph.Extended codes start
      ((s.allocate (opaqueObject task .task (.task (.finished v)))).1.allocate
        (opaqueObject promise .promise (.promise s.next))).1 :=
  .promise (.finished graph.extended value first) (CertiLean.Runtime.Heap.insert_self _ _ _) second

/-- The count that `lean_task_pure` gives, the one that `lean_task_spawn` gives, and the two that no release
changes. A count of one thread ends below 2^31 and a shared one below 0x60000000. -/
example : CountHeld (.singleThreaded 1) ∧ CountHeld (.multiThreaded 1) ∧ CountHeld .uncounted ∧
    CountHeld .stuck ∧ ¬ CountHeld (.singleThreaded (2 ^ 31)) ∧ ¬ CountHeld (.multiThreaded 0x60000000) ∧
    ¬ CountHeld (.singleThreaded 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, fun held => ?_, fun held => ?_, fun held => ?_⟩
  · exact Nat.one_pos
  · change 1 + 0 < 2 ^ 31; decide
  · exact Nat.one_pos
  · change 1 + 0 < 0x60000000; decide
  · exact Nat.lt_irrefl _ (show 2 ^ 31 + 0 < 2 ^ 31 from held.2)
  · exact Nat.lt_irrefl _ (show 0x60000000 + 0 < 0x60000000 from held.2)
  · exact Nat.lt_irrefl _ (show 0 < 0 from held.1)

/-- **No source run frees an object that the runtime frees with other code**: a release that starts at
the last reference, of one thread or shared, to a task, a promise or an external object whose finalizer
may release Lean objects does not end. So a claim says nothing of such a run. -/
theorem not_released {s t : CertiLean.Runtime.State} {a : Nat} {object : CertiLean.Runtime.HeapObject}
    (found : s.heap a = some object) (last : object.header.references.Final)
    (other : object.payload.synchronousChildren? = none) :
    ¬ CertiLean.Runtime.SynchronousRelease [.heap a] s [] t := by
  intro run
  cases run with
  | tail step _ =>
    cases step with
    | uncounted lookup single =>
      cases found.symm.trans lookup
      rw [single] at last
      cases last
    | nonfinal lookup decrement =>
      cases found.symm.trans lookup
      cases last.decrementNonfinal_eq_none.symm.trans decrement
    | final lookup _ children =>
      cases found.symm.trans lookup
      cases other.symm.trans children

/-- An event-loop handle, at a count of one thread or at an atomic one. -/
example {s t : CertiLean.Runtime.State} {a cls data : Nat} {rc : CertiLean.Runtime.RefCount}
    (class_ : ¬ CertiLean.Runtime.PlainClass cls) (last : rc.Final)
    (found : s.heap a = some (opaqueObject rc .external (.external cls data))) :
    ¬ CertiLean.Runtime.SynchronousRelease [.heap a] s [] t :=
  not_released found last (by simp [opaqueObject, CertiLean.Runtime.Payload.synchronousChildren?, class_])

/-- A finished task and a promise. -/
example {s t : CertiLean.Runtime.State} {a b : Nat} {v : SourceValue} {rc : CertiLean.Runtime.RefCount}
    (last : rc.Final) (found : s.heap a = some (opaqueObject rc .task (.task (.finished v))) ∨
      s.heap a = some (opaqueObject rc .promise (.promise b))) :
    ¬ CertiLean.Runtime.SynchronousRelease [.heap a] s [] t :=
  found.elim (not_released · last rfl) (not_released · last rfl)

/-- The tie allows an external object of any class at any count: a loop that frees one is only asked
for at a plain class, a file or a lock. -/
example (rc : CertiLean.Runtime.RefCount) (cls data : Nat) :
    (opaqueObject rc .external (.external cls data)).Released true true true true true :=
  .of_external rfl

/-- The tie still excludes a counted closure with too many fixed arguments, at both kinds of count. -/
example (rc : CertiLean.Runtime.RefCount) (counted : rc.count?.isSome) (f : Name) (n : Nat)
    (args : List SourceValue) (long : 2 ^ 16 ≤ args.length) :
    ¬ (⟨⟨rc, 245, 0⟩, .closure f n args⟩ : CertiLean.Runtime.HeapObject).Released true true true true true := by
  obtain ⟨count, eq⟩ := Option.isSome_iff_exists.mp counted
  intro held
  rcases held count args eq rfl with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h, fits⟩ | ⟨_, _, h⟩ |
    ⟨_, _, ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
  omega

opaque packaged : NonemptyType.{0} := ⟨Nat, inferInstance⟩

def hidden (_ : packaged.type) : Unit := ()
def visible (_ : packaged.type) (_ : Task Nat) : Unit := ()

opaque indexed (_ : Type) : NonemptyType.{0} := ⟨Nat, inferInstance⟩

def indexedHidden (α : Type) (_ : (indexed α).type) : Unit := ()
def indexedVisible (_ : (indexed (Task Nat)).type) : Unit := ()

def Branch : List Type → Type
  | [] => Nat
  | α :: _ => α → Nat

def TaskBranch : List Type → Type
  | [] => Nat
  | _ :: _ => Task Nat

def branches (xs : List Type) (_ : Branch xs) : Unit := ()
def taskBranches (xs : List Type) (_ : TaskBranch xs) : Unit := ()

/-- The effects of a monad, as `Std.Do.PostShape` lists them. -/
inductive Shape where
  | pure
  | arg (state : Type) (rest : Shape)
  | except (error : Type) (rest : Shape)

/-- A type by recursion on a shape, as `Std.Do.ExceptConds` is one. Its functions exist at run time: `ULift Prop` is
no type former. -/
def Conditions : Shape → Type
  | .pure => Unit
  | .arg _ rest => Conditions rest
  | .except error rest => (error → ULift Prop) × Conditions rest

/-- The same with a task at one constructor. -/
def TaskConditions : Shape → Type
  | .pure => Unit
  | .arg _ rest => TaskConditions rest × Unit
  | .except _ rest => Task Nat × TaskConditions rest

def conditions (shape : Shape) (_ : (Nat → ULift Prop) × Conditions shape) : Unit := ()
def taskConditions (shape : Shape) (_ : (Nat → ULift Prop) × TaskConditions shape) : Unit := ()

/-- A type that needs both of its arguments. -/
def Both (flag : Bool) (shape : Shape) : Type :=
  match shape, flag with
  | .pure, _ => Unit
  | _, true => List Nat
  | _, false => String

def both (flag : Bool) (shape : Shape) (_ : Both flag shape) : Unit := ()

/-- A type computed from a value of an indexed family. -/
inductive Flag : Bool → Type where
  | on : Flag true
  | off : Flag false

def AtFlag {b : Bool} : Flag b → Type
  | .on => Nat
  | .off => String

def atFlag (b : Bool) (flag : Flag b) (_ : AtFlag flag) : Unit := ()

/-- A type that no case analysis reduces. -/
opaque unknown : Shape → Type

def atUnknown (shape : Shape) (_ : unknown shape) : Unit := ()

run_meta do
  if ← graphArguments ``hidden then throwError "ordinary graphs cannot place opaque inputs"
  unless ← extendedGraphArguments ``hidden do throwError "missing opaque layout"
  if ← graphArguments ``visible then throwError "ordinary graphs have no tasks"
  unless ← extendedGraphArguments ``visible do throwError "extended graphs have tasks"

  if ← graphArguments ``indexedHidden then throwError "ordinary graphs cannot place opaque inputs"
  unless ← extendedGraphArguments ``indexedHidden do throwError "missing opaque layout"

  -- A type computed from a value is searched at every constructor of the value.
  for name in [``branches, ``conditions, ``both] do
    unless (← graphArguments name) && (← extendedGraphArguments name) do
      throwError "missing argument coverage for {name}"
  for name in [``indexedVisible, ``taskBranches, ``taskConditions] do
    if ← graphArguments name then throwError "overlooked task for {name}"
    unless ← extendedGraphArguments name do throwError "missing argument coverage for {name}"
  for name in [``atFlag, ``atUnknown] do
    if (← graphArguments name) || (← extendedGraphArguments name) then
      throwError "the types of {name} do not show what they hold"
  -- What a function among the arguments holds stays a restriction of the claims at plain graphs.
  for name in [``branches, ``conditions] do
    unless (← takenBy name) == .objects true do throwError "{name} takes {repr (← takenBy name)}"
  unless (← takenBy ``both) == .arrays do throwError "a string was overlooked"

/-! ## A type inside an index -/

/-- A type as a field of a value. -/
structure Box where
  carrier : Type

/-- A family whose index holds a type, with a field of this type. The second constructor keeps the box an index: Lean
makes a parameter of an index that is a variable in every constructor. -/
inductive Boxed : Box → Type 1 where
  | mk (box : Box) (content : box.carrier) : Boxed box
  | unit : Boxed ⟨Unit⟩

/-- The content of the argument is a task. The type of the field does not show it. -/
def boxedTask (x : Boxed ⟨Task Unit⟩) : Boxed ⟨Task Unit⟩ := x

/-- A family with the first one at its own index. -/
inductive Nested : Box → Type 1 where
  | mk (box : Box) (content : Boxed box) : Nested box
  | unit : Nested ⟨Unit⟩

def nestedTask (_ : Nested ⟨Task Unit⟩) : Unit := ()

/-- The index of a family without such a field says nothing about its values. -/
inductive Tagged : Box → Type 1 where
  | task : Tagged ⟨Task Unit⟩
  | number (n : Nat) : Tagged ⟨Unit⟩

def taggedTask (_ : Tagged ⟨Task Unit⟩) : Unit := ()

open CertiLean.Tactic.Certify in
run_meta do
  -- The answer is never that the argument holds no task.
  for name in [``boxedTask, ``nestedTask] do
    let found := [← Assumed.takes [``Task] name, ← Assumed.takes Assumed.unreachedTypes name,
      ← Assumed.unresolved name]
    unless found.all (· == .hidden) do throwError "{name} holds {repr found}"
    unless (← takenBy name) == .objects true do throwError "{name} takes {repr (← takenBy name)}"
  unless (← Assumed.takes Assumed.unreachedTypes ``taggedTask) == .nothing do throwError "a value of no constructor"

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean boxedTask

-- The claim in the report is about callers whose hidden values hold no task.
open CertiLean.Tactic.Certify in
run_meta do
  let env ← getEnv
  let certified := ``boxedTask ++ `certified
  let claim ← reportedClaim ``boxedTask (certified ++ `refines)
    ((certificateSuffixes.map (certified ++ ·)).toArray.filter env.contains)
  unless claim.domains == #[.reachedValues] do
    throwError "{claim.reported} is reported with the domains {claim.domains.map (·.name)}"

/-! ## A visible task

The claims for caller heaps (`certified.callerHeaps`, as certify sets it) have no premise on the memory, and they
cover a task of the caller. A body that releases nothing reads only the counts, so its claim is at every
`CountedPlacement`. The release of a constructor object reads the blocks of its fields, and the argument graphs
have them. -/

/-- Another reference to a task. -/
def twice (task : Task Nat) : Task Nat × Task Nat := (task, task)

/-- A task in a field, and a value without one. -/
inductive Later where
  | now (value : Nat)
  | later (task : Task Nat)

/-- A finished task for the value, or the task of the field. -/
def Later.task : Later → Task Nat
  | .now value => .pure value
  | .later task => task

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.callerHeaps true in
certilean twice
#assert_axioms twice.certified.refines twice.certified.total

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.callerHeaps true in
certilean Later.task

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms twice.certified.refines_placed Later.task.certified.refines_graph

open CertiLean.Tactic.Certify in
run_meta do
  let env ← getEnv
  for (name, suffix) in [(``twice, `refines_placed), (``Later.task, `refines_graph)] do
    let certified := name ++ `certified
    let claim ← reportedClaim name (certified ++ `refines)
      ((certificateSuffixes.map (certified ++ ·)).toArray.filter env.contains)
    unless claim.reported == certified ++ suffix && claim.premises? == some #[] &&
        claim.domains.isEmpty do
      throwError "{claim.reported}: {claim.premises?}, {claim.domains.map (·.name)}"

/-! ## External handles -/

/-- Every argument graph can acquire a handle. The construction realizes all earlier
objects, then lays out the handle's tag, count, class and data pointer. -/
theorem handleWords {codes : Name → Value} {start s : CertiLean.Runtime.State}
    {layout : RouteNeeds} {strings : Prop} {reserved : Block → Prop}
    {w : BlockAllocation} {m : Memory.State} {rc : CertiLean.Runtime.RefCount}
    (graph : HeapGraph.Extended codes start s)
    (held : HeapHeld layout codes strings reserved w start m) (counts : CountHeld rc)
    (cls data : Nat) :
    let next := (s.allocate (opaqueObject rc .external (.external cls data))).1
    HeapGraph.Extended codes start next ∧ GraphValue next (.heap s.next) ∧
      ∃ later before out, w.Extends later ∧
        HeapHeld layout codes strings reserved later s before ∧
        HeapHeld layout codes strings reserved later.extend next out ∧
        HeaderTagRelation out before.nextBlock CertiLean.Runtime.SpecialTag.external.encode ∧
        (∃ r, DecRef.CountAt out before.nextBlock Offset.zero r ∧ rc.Encodes r) ∧
        out.load .int64 before.nextBlock 8 = some (RefCountRuntimeLayer.classWord cls) ∧
        ∃ b, out.load .int64 before.nextBlock 16 = some (.pointer b Offset.zero) := by
  obtain ⟨later, before, ext, _, _, prior, _⟩ := graph.realize held
  obtain ⟨out, _, placed, tag, count, words⟩ :=
    prior.exists_opaque (.external cls data) counts
  exact ⟨.external graph cls data counts, .pointer (CertiLean.Runtime.Heap.insert_self _ _ _),
    later, before, out, ext, prior, placed, tag, count, words 0 _ rfl, _, words 1 _ rfl⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms handleWords

/-- A user type with no entry in the foreign table. -/
opaque UnknownHandle : Type

def unknownHandle (_ : UnknownHandle) : Unit := ()

def withFile (_ : Option IO.FS.Handle) : Unit := ()

def withLock (_ : Std.BaseMutex) : Unit := ()

def withSocket (_ : Std.Internal.UV.TCP.Socket) : Unit := ()

run_meta do
  for name in [``withFile, ``withLock, ``withSocket] do
    if ← graphArguments name then throwError "ordinary graph accepted {name}"
    unless ← extendedGraphArguments name do throwError "missing handle layout for {name}"
  if ← extendedGraphArguments ``unknownHandle then throwError "unrecognized handle"

end CertiLeanTest.Certify.OpaqueGraph
