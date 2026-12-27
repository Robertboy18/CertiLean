/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.ArrayCall
public import CertiLean.Source.Claim.NameCall
public import CertiLean.Source.Claim.NumberCall
public import CertiLean.Source.Ownership.Reuse

/-! # The answers of foreign calls

A foreign call may return any object of its declared result type. This module describes such an
answer as a tree and says what the call does to the source state.

* `Answer`: the tree of the value that a call returns. A leaf `argument i` is the `i`-th argument
  of the C call, which the answer then shares. Unboxed scalars and immediates are no objects of the
  heap. Every other node is a new object of its own, so no answer has one new object at two places. An
  external object has its class, and its C++ object is left open. A task has not ended, and what it runs
  is left open.
* `Answer.run`: allocate the new objects, children first, in field order.
* `Shape`: what the declared type says of an answer: which constructors, how many fields, which
  widths and bounds of the scalar fields. `Shape.Has` relates the two.
* `Answer.At`: the heap spells a tree at a value. A call reads an argument of a known type this way.
* `Shape.sample`: every shape that passes the check `Shape.good` has an answer that fits the
  allocation functions, so no row of a table built from checked shapes is empty.

The tree says nothing about which answer the system gives. Two calls with the same arguments in the
same state may have different answers.
-/

@[expose] public section

namespace CertiLean.Source.Model

open CertiLean.Runtime

/-- The tree of objects that a foreign call returns. -/
inductive Answer where
  /-- The `i`-th argument of the C call, shared with the caller. -/
  | argument (i : Nat)
  /-- An unboxed scalar. Only a whole answer can be one. -/
  | scalar (x : Scalar)
  /-- An immediate object: a constructor without fields or a boxed small number. -/
  | tagged (n : Nat)
  /-- An integer, immediate when it is small. -/
  | integer (i : Int)
  /-- A natural number, immediate when it is small. -/
  | natural (n : Nat)
  /-- A new string. -/
  | text (s : String)
  /-- A new byte array with the given capacity. -/
  | bytes (capacity : Nat) (data : List UInt8)
  /-- A new constructor object with its scalar bytes. -/
  | node (tag : Nat) (fields : List Answer) (area : List UInt8)
  /-- A new array with the given capacity. -/
  | array (capacity : Nat) (elements : List Answer)
  /-- A new external object: its class, and whether its count is atomic. The C++ object that it points to
  is not named: no rule reads the pointer, and as long as one lock is alive the runtime cannot return
  another one with the same pointer. -/
  | external (cls : Nat) (shared : Bool)
  /-- A new task that has not ended (`alloc_task`, object.cpp:1190). The task manager holds one more
  reference to it when `kept`. -/
  | task (kept : Bool)
  /-- A new promise with its task (`lean_promise_new`, object.cpp:1331). Its count is atomic when `shared`:
  the event loop makes its promises so (`mk_mt_promise`, uv/util.h:76). -/
  | promise (shared : Bool)

namespace Answer

/-- A fresh record owns one reference to each of its children. -/
def record (tag : Nat) (fields : List Value) (area : List UInt8) : HeapObject :=
  ⟨⟨.singleThreaded 1, tag, fields.length⟩, .constructor fields [] area⟩

/-- A fresh byte array. -/
def byteObject (capacity : Nat) (data : List UInt8) : HeapObject :=
  ⟨⟨.singleThreaded 1, SpecialTag.scalarArray.encode, 1⟩, .scalarArray 1 data.length capacity data⟩

/-- A fresh external object. `lean_mark_mt` gives it an atomic count. The second number of the payload has
no meaning: no rule reads it, and what relates the object to C memory (`ExternalHeld`) does not either. -/
def externalObject (cls : Nat) (shared : Bool) : HeapObject :=
  ⟨⟨if shared then .multiThreaded 1 else .singleThreaded 1, SpecialTag.external.encode, 0⟩,
    .external cls 0⟩

/-- A fresh task without a value. Its count is atomic from the start (`lean_set_task_header`,
object.cpp:1180), and the task manager has the second reference of a task that is `kept`. -/
def taskObject (kept : Bool) (state : TaskState) : HeapObject :=
  ⟨⟨.multiThreaded (if kept then 2 else 1), SpecialTag.task.encode, 0⟩, .task state⟩

/-- A fresh promise, which owns one reference to its task. -/
def promiseObject (shared : Bool) (task : Address) : HeapObject :=
  ⟨⟨if shared then .multiThreaded 1 else .singleThreaded 1, SpecialTag.promise.encode, 0⟩, .promise task⟩

mutual

/-- Allocate precisely the nodes of the answer, in field order. `args` are the arguments of the C
call. -/
def run (args : List Value) : Answer → State → State × Value
  | .argument i, s => (s, args.getD i (.tagged 0))
  | .scalar x, s => (s, .scalar x)
  | .tagged n, s => (s, .tagged n)
  | .integer i, s => if IntSmall i then (s, .tagged (intPayload i)) else s.allocate (intObject i)
  | .natural n, s => if n < smallNatBound RuntimeLimits.lean64 then (s, .tagged n) else
      s.allocate (intObject n)
  | .text x, s => s.allocate (.initialString x)
  | .bytes capacity data, s => s.allocate (byteObject capacity data)
  | .node tag xs area, s =>
    let (t, vs) := runs args xs s
    t.allocate (record tag vs area)
  | .array capacity xs, s =>
    let (t, vs) := runs args xs s
    t.allocate (arrayObject capacity vs)
  | .external cls shared, s => s.allocate (externalObject cls shared)
  | .task kept, s => s.allocate (taskObject kept .running)
  | .promise shared, s =>
    (s.allocate (taskObject false .promised)).1.allocate (promiseObject shared s.next)

/-- Allocate the trees of a list in order. -/
def runs (args : List Value) : List Answer → State → State × List Value
  | [], s => (s, [])
  | x :: xs, s =>
    let (t, v) := x.run args s
    let (u, vs) := runs args xs t
    (u, v :: vs)

end

mutual

/-- The arguments that an answer shares, one entry for each new reference. -/
def kept : Answer → List Nat
  | .argument i => [i]
  | .node _ xs _ | .array _ xs => allKept xs
  | _ => []

/-- The arguments that the trees of a list share. -/
def allKept : List Answer → List Nat
  | [] => []
  | x :: xs => x.kept ++ allKept xs

end

mutual

/-- The answer has a new object that no tree spells: an external object, a task or a promise. -/
def opens : Answer → Bool
  | .external .. | .task _ | .promise _ => true
  | .node _ xs _ | .array _ xs => anyOpens xs
  | _ => false

/-- Some tree of the list has a new object that no tree spells. -/
def anyOpens : List Answer → Bool
  | [] => false
  | x :: xs => x.opens || anyOpens xs

end

/-- An answer that a field or a slot can hold. -/
def boxed : Answer → Bool
  | .scalar _ => false
  | _ => true

mutual

/-- Sizes and tags fit the LP64 allocation functions, no field is an unboxed scalar, and an external
object without an atomic count has a plain class (`PlainClass`): the runtime shares each object at once
whose finalizer may release a Lean object. -/
def Fits : Answer → Prop
  | .tagged n => n < smallNatBound RuntimeLimits.lean64
  | .text s => 32 + (s.utf8ByteSize + 1) < UInt64.size
  | .bytes capacity data => data.length ≤ capacity ∧ 24 + capacity < UInt64.size
  | .node tag xs area =>
    tag ≤ RuntimeLimits.lean64.maxCtorTag ∧ xs.length < RuntimeLimits.lean64.maxCtorFields ∧
      area.length < RuntimeLimits.lean64.maxCtorScalarBytes ∧ AllFit xs
  | .array capacity xs => xs.length ≤ capacity ∧ CapacityFits capacity ∧ AllFit xs
  | .external cls shared => shared = true ∨ PlainClass cls
  | _ => True

/-- Every tree of the list fits and is an object. -/
def AllFit : List Answer → Prop
  | [] => True
  | x :: xs => x.boxed = true ∧ x.Fits ∧ AllFit xs

end

mutual

/-- The heap of `s` spells the tree at `v`. Counts and capacities do not matter for a read. No tree says
what an external object, a task or a promise holds, so none is spelled by a tree. -/
def At (s : State) : Answer → Value → Prop
  | .argument _, _ | .external .., _ | .task _, _ | .promise _, _ => False
  | .scalar x, v => v = .scalar x
  | .tagged n, v => v = .tagged n
  | .integer i, v => if IntSmall i then v = .tagged (intPayload i) else
      ∃ a o, v = .heap a ∧ s.heap a = some o ∧ o.payload = .mpz i
  | .natural n, v => if n < smallNatBound RuntimeLimits.lean64 then v = .tagged n else
      ∃ a o, v = .heap a ∧ s.heap a = some o ∧ o.payload = .mpz n
  | .text t, v => StringAt s t v
  | .bytes _ data, v => ∃ a o size capacity, v = .heap a ∧ s.heap a = some o ∧
      o.payload = .scalarArray 1 size capacity data
  | .node tag xs area, v => ∃ a o vs, v = .heap a ∧ s.heap a = some o ∧ o.header.tag = tag ∧
      o.payload = .constructor vs [] area ∧ AllAt s xs vs
  | .array _ xs, v => ∃ a o size capacity vs, v = .heap a ∧ s.heap a = some o ∧
      o.payload = .array size capacity vs ∧ AllAt s xs vs

/-- The heap spells the trees at the values, one by one. -/
def AllAt (s : State) : List Answer → List Value → Prop
  | [], [] => True
  | x :: xs, v :: vs => x.At s v ∧ AllAt s xs vs
  | _, _ => False

end

/-- The value of an answer other than a scalar is an object, when the arguments that it shares are. -/
theorem run_isObject {args : List Value} (x : Answer) {s : State}
    (shares : ∀ i ∈ x.kept, (args.getD i (.tagged 0)).IsObject) (boxed : x.boxed = true) :
    (x.run args s).2.IsObject := by
  cases x with
  | argument i => exact shares i (by simp [kept])
  | scalar => cases boxed
  | integer | natural => rw [run]; split <;> trivial
  | _ => trivial

end Answer

/-- What a declared type says of its objects, as the compiler lays them out. -/
inductive Shape where
  /-- Exactly the immediate object `n`: a constructor without fields. -/
  | nullary (n : Nat)
  /-- An immediate object under `count`: a boxed number or a boxed enumeration. -/
  | small (count : Nat)
  /-- An unboxed scalar of the kind under `count`. Only a whole answer can be one. -/
  | scalar (kind : ScalarKind) (count : Nat)
  | integer
  | natural
  | text
  | bytes
  /-- An external object, whose new count is atomic when `shared`. -/
  | external (shared : Bool)
  /-- A task that has not ended, with one more reference when `kept`. -/
  | task (kept : Bool)
  /-- A promise, whose new count is atomic when `shared`. -/
  | promise (shared : Bool)
  /-- An array, of the given length when there is one. -/
  | array (length : Option Nat) (element : Shape)
  /-- A constructor with the given fields. A scalar field has a width in bytes and a bound. -/
  | node (tag : Nat) (fields : List Shape) (scalars : List (Nat × Nat))
  | either (left right : Shape)

/-- The scalar area holds one number for each field, in order, each under its bound. -/
def ScalarFields : List (Nat × Nat) → List UInt8 → Prop
  | [], bytes => bytes = []
  | (width, count) :: fields, bytes => ∃ n < count, ∃ rest, ScalarFields fields rest ∧
      bytes = (List.range width).map (fun i => UInt8.ofNat (n / 256 ^ i)) ++ rest

/-- The word of a scalar of the kind. -/
def _root_.CertiLean.Source.ScalarKind.of (n : Nat) : ScalarKind → Scalar
  | .uint8 => .uint8 (UInt8.ofNat n)
  | .uint16 => .uint16 (UInt16.ofNat n)
  | .uint32 => .uint32 (UInt32.ofNat n)
  | .uint64 => .uint64 (UInt64.ofNat n)
  | .usize => .usize (UInt64.ofNat n)

namespace Shape

mutual

/-- The answer has the shape. A string of the answer may be one of the arguments `strings`. -/
def Has (strings : List Nat) : Shape → Answer → Prop
  | .nullary n, x => x = .tagged n
  | .small count, x => ∃ n < count, x = .tagged n
  | .scalar kind count, x => ∃ n < count, x = .scalar (kind.of n)
  | .integer, x => ∃ i, x = .integer i
  | .natural, x => ∃ n, x = .natural n
  | .text, x => (∃ s, x = .text s) ∨ ∃ i ∈ strings, x = .argument i
  | .bytes, x => ∃ capacity data, x = .bytes capacity data
  | .external shared, x => ∃ cls, x = .external cls shared
  | .task kept, x => x = .task kept
  | .promise shared, x => x = .promise shared
  | .array length element, x => ∃ capacity xs, x = .array capacity xs ∧
      (∀ n ∈ length, xs.length = n) ∧ ∀ y ∈ xs, element.Has strings y
  | .node tag fields scalars, x => ∃ xs area, x = .node tag xs area ∧
      HasAll strings fields xs ∧ ScalarFields scalars area
  | .either left right, x => left.Has strings x ∨ right.Has strings x

/-- The answers have the shapes, one by one. -/
def HasAll (strings : List Nat) : List Shape → List Answer → Prop
  | [], xs => xs = []
  | shape :: shapes, xs => ∃ x rest, xs = x :: rest ∧ shape.Has strings x ∧
      HasAll strings shapes rest

end

mutual

/-- Some part of the shape has the property `p`. -/
def any (p : Shape → Bool) : Shape → Bool
  | .array length element => p (.array length element) || element.any p
  | .node tag fields scalars => p (.node tag fields scalars) || anyOf p fields
  | .either left right => left.any p || right.any p
  | shape => p shape

/-- Some part of a shape of the list has the property `p`. -/
def anyOf (p : Shape → Bool) : List Shape → Bool
  | [] => false
  | shape :: shapes => shape.any p || anyOf p shapes

end

/-- No alternative of the shape is an unboxed scalar. -/
def boxed : Shape → Bool
  | .scalar .. => false
  | .either left right => left.boxed && right.boxed
  | _ => true

/-- A string. -/
def isText : Shape → Bool
  | .text => true
  | _ => false

/-- An array of objects. -/
def isArray : Shape → Bool
  | .array .. => true
  | _ => false

/-- A byte array. -/
def isBytes : Shape → Bool
  | .bytes => true
  | _ => false

/-- A constructor with scalar fields. -/
def hasArea : Shape → Bool
  | .node _ _ (_ :: _) => true
  | _ => false

/-- An object that no tree spells: an external object, a task or a promise. -/
def isOpaque : Shape → Bool
  | .external _ | .task _ | .promise _ => true
  | _ => false

/-- A task or a promise. Another thread gives it its value. -/
def isPending : Shape → Bool
  | .task _ | .promise _ => true
  | _ => false

mutual

/-- One answer of the shape. -/
def sample : Shape → Answer
  | .nullary n => .tagged n
  | .small _ => .tagged 0
  | .scalar kind _ => .scalar (kind.of 0)
  | .integer => .integer 0
  | .natural => .natural 0
  | .text => .text ""
  | .bytes => .bytes 0 []
  | .external shared => .external 0 shared
  | .task kept => .task kept
  | .promise shared => .promise shared
  | .array length element => .array (length.getD 0) (List.replicate (length.getD 0) element.sample)
  | .node tag fields scalars => .node tag (samples fields)
      (List.replicate (scalars.map Prod.fst).sum 0)
  | .either left _ => left.sample

/-- One answer of each shape. -/
def samples : List Shape → List Answer
  | [] => []
  | shape :: shapes => shape.sample :: samples shapes

end

mutual

/-- No bound is zero, the sample fits the allocation functions, and no field is an unboxed scalar.
The left side of an alternative is the one that is sampled. -/
def good : Shape → Bool
  | .nullary n => decide (n < smallNatBound RuntimeLimits.lean64)
  | .small count | .scalar _ count => decide (0 < count)
  | .array length element => decide (length.getD 0 < 2 ^ 32) && element.boxed && element.good
  | .node tag fields scalars => decide (tag ≤ RuntimeLimits.lean64.maxCtorTag) &&
      decide (fields.length < RuntimeLimits.lean64.maxCtorFields) &&
      decide ((scalars.map Prod.fst).sum < RuntimeLimits.lean64.maxCtorScalarBytes) &&
      scalars.all (fun field => decide (0 < field.2)) && allGood fields
  | .either left _ => left.good
  | _ => true

/-- Every shape of the list is good and boxed. -/
def allGood : List Shape → Bool
  | [] => true
  | shape :: shapes => shape.boxed && shape.good && allGood shapes

end

mutual

/-- An answer of a shape shares only strings among the arguments. -/
theorem Has.shared {strings : List Nat} : ∀ {shape : Shape} {x : Answer}, shape.Has strings x →
    ∀ i ∈ x.kept, i ∈ strings
  | .text, _, .inr ⟨_, member, eq⟩, i, inside => by
    subst eq
    rw [Answer.kept, List.mem_singleton] at inside
    exact inside ▸ member
  | .text, _, .inl ⟨_, eq⟩, _, inside => by subst eq; simp [Answer.kept] at inside
  | .nullary _, _, eq, _, inside | .task _, _, eq, _, inside | .promise _, _, eq, _, inside => by
    rw [Has] at eq
    subst eq
    simp [Answer.kept] at inside
  | .small _, _, ⟨_, _, eq⟩, _, inside | .scalar .., _, ⟨_, _, eq⟩, _, inside
  | .bytes, _, ⟨_, _, eq⟩, _, inside | .external _, _, ⟨_, eq⟩, _, inside
  | .integer, _, ⟨_, eq⟩, _, inside | .natural, _, ⟨_, eq⟩, _, inside => by
    subst eq
    simp [Answer.kept] at inside
  | .array _ element, _, ⟨_, xs, eq, _, all⟩, i, inside => by
    subst eq
    rw [Answer.kept] at inside
    have each : ∀ (l : List Answer), (∀ y ∈ l, element.Has strings y) → ∀ i ∈ Answer.allKept l, i ∈ strings := by
      intro l
      induction l with
      | nil => intro _ _ h; simp [Answer.allKept] at h
      | cons y l ih =>
        intro all i h
        rw [Answer.allKept, List.mem_append] at h
        rcases h with h | h
        · exact Has.shared (all y List.mem_cons_self) i h
        · exact ih (fun z hz => all z (List.mem_cons_of_mem _ hz)) i h
    exact each xs all i inside
  | .node _ _ _, _, ⟨_, _, eq, all, _⟩, i, inside => by
    subst eq
    rw [Answer.kept] at inside
    exact HasAll.shared all i inside
  | .either _ _, _, .inl has, i, inside => Has.shared has i inside
  | .either _ _, _, .inr has, i, inside => Has.shared has i inside

/-- The answers of a list of shapes share only strings among the arguments. -/
theorem HasAll.shared {strings : List Nat} : ∀ {shapes : List Shape} {xs : List Answer},
    HasAll strings shapes xs → ∀ i ∈ Answer.allKept xs, i ∈ strings
  | [], _, eq, _, inside => by
    rw [HasAll] at eq
    subst eq
    simp [Answer.allKept] at inside
  | _ :: _, _, ⟨_, _, eq, head, rest⟩, i, inside => by
    subst eq
    rw [Answer.allKept, List.mem_append] at inside
    exact inside.elim (Has.shared head i) (HasAll.shared rest i)

end

mutual

/-- An answer has a new object that no tree spells only when its shape names one. -/
theorem Has.opens {strings : List Nat} :
    ∀ {shape : Shape} {x : Answer}, shape.Has strings x →
      x.opens = true → shape.any isOpaque = true
  | .external _, _, _, _ | .task _, _, _, _ | .promise _, _, _, _ => rfl
  | .text, _, .inr ⟨_, _, eq⟩, on | .text, _, .inl ⟨_, eq⟩, on => by subst eq; simp [Answer.opens] at on
  | .nullary _, _, eq, on => by
    rw [Has] at eq
    subst eq
    simp [Answer.opens] at on
  | .small _, _, ⟨_, _, eq⟩, on | .scalar .., _, ⟨_, _, eq⟩, on | .bytes, _, ⟨_, _, eq⟩, on
  | .integer, _, ⟨_, eq⟩, on | .natural, _, ⟨_, eq⟩, on => by
    subst eq
    simp [Answer.opens] at on
  | .array _ element, _, ⟨_, xs, eq, _, all⟩, on => by
    subst eq
    rw [Answer.opens] at on
    have each : ∀ (l : List Answer), (∀ y ∈ l, element.Has strings y) →
        Answer.anyOpens l = true → element.any isOpaque = true := by
      intro l
      induction l with
      | nil => intro _ h; simp [Answer.anyOpens] at h
      | cons y l ih =>
        intro all h
        rw [Answer.anyOpens, Bool.or_eq_true] at h
        exact h.elim (Has.opens (all y List.mem_cons_self))
          (ih fun z hz => all z (List.mem_cons_of_mem _ hz))
    rw [any, Bool.or_eq_true]
    exact .inr (each xs all on)
  | .node _ _ _, _, ⟨_, _, eq, all, _⟩, on => by
    subst eq
    rw [Answer.opens] at on
    rw [any, Bool.or_eq_true]
    exact .inr (HasAll.opens all on)
  | .either _ _, _, .inl has, on => by
    rw [any, Bool.or_eq_true]
    exact .inl (Has.opens has on)
  | .either _ _, _, .inr has, on => by
    rw [any, Bool.or_eq_true]
    exact .inr (Has.opens has on)

/-- The answers of a list of shapes have a new external object only when a shape names one. -/
theorem HasAll.opens {strings : List Nat} :
    ∀ {shapes : List Shape} {xs : List Answer}, HasAll strings shapes xs →
      Answer.anyOpens xs = true → anyOf isOpaque shapes = true
  | [], _, eq, on => by
    rw [HasAll] at eq
    subst eq
    simp [Answer.anyOpens] at on
  | _ :: _, _, ⟨_, _, eq, head, rest⟩, on => by
    subst eq
    rw [Answer.anyOpens, Bool.or_eq_true] at on
    rw [anyOf, Bool.or_eq_true]
    exact on.imp (Has.opens head) (HasAll.opens rest)

end

/-- An answer of a shape without scalar alternatives is no scalar. -/
theorem Has.boxed {strings : List Nat} : ∀ {shape : Shape} {x : Answer}, shape.Has strings x →
    shape.boxed = true → x.boxed = true
  | .nullary _, _, eq, _ | .task _, _, eq, _ | .promise _, _, eq, _ => by
    rw [Has] at eq; subst eq; rfl
  | .text, _, .inl ⟨_, eq⟩, _ | .text, _, .inr ⟨_, _, eq⟩, _ | .small _, _, ⟨_, _, eq⟩, _
  | .integer, _, ⟨_, eq⟩, _ | .natural, _, ⟨_, eq⟩, _ | .bytes, _, ⟨_, _, eq⟩, _
  | .external _, _, ⟨_, eq⟩, _ | .array .., _, ⟨_, _, eq, _⟩, _
  | .node .., _, ⟨_, _, eq, _⟩, _ => by subst eq; rfl
  | .either _ _, _, .inl has, on => has.boxed (Bool.and_eq_true_iff.mp on).1
  | .either _ _, _, .inr has, on => has.boxed (Bool.and_eq_true_iff.mp on).2

/-- Zero bytes are a scalar area when no bound is zero. -/
private theorem zeros : ∀ {scalars : List (Nat × Nat)},
    (scalars.all fun field => decide (0 < field.2)) = true →
      ScalarFields scalars (List.replicate (scalars.map Prod.fst).sum 0)
  | [], _ => rfl
  | (width, count) :: scalars, all => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at all
    refine ⟨0, all.1, _, zeros all.2, ?_⟩
    rw [List.map_cons, List.sum_cons, ← List.replicate_append_replicate]
    congr 1
    exact (List.ext_getElem (by simp) fun i _ _ => by simp).symm

mutual

/-- **Every checked shape has an answer that the allocation functions can build.** -/
theorem sample_has (strings : List Nat) : ∀ {shape : Shape}, shape.good = true →
    shape.Has strings shape.sample ∧ shape.sample.Fits
  | .nullary n, h => ⟨by rw [Has, sample], by simpa [sample, Answer.Fits, good] using h⟩
  | .small count, h => ⟨⟨0, by simpa [good] using h, rfl⟩, by rw [sample, Answer.Fits]; decide⟩
  | .scalar _ count, h => ⟨⟨0, by simpa [good] using h, rfl⟩, trivial⟩
  | .integer, _ => ⟨⟨0, rfl⟩, trivial⟩
  | .natural, _ => ⟨⟨0, rfl⟩, trivial⟩
  | .text, _ => ⟨.inl ⟨"", rfl⟩, by rw [sample, Answer.Fits]; decide⟩
  | .bytes, _ => ⟨⟨0, [], rfl⟩, by rw [sample, Answer.Fits]; decide⟩
  | .external _, _ => ⟨⟨0, rfl⟩, .inr rfl⟩
  | .task _, _ | .promise _, _ => ⟨by rw [Has, sample], trivial⟩
  | .array length element, h => by
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨small, boxed⟩, ok⟩ := h
    have one := sample_has strings ok
    have all : ∀ n, Answer.AllFit (List.replicate n element.sample) := by
      intro n
      induction n with
      | zero => trivial
      | succ n ih => exact ⟨one.1.boxed boxed, one.2, ih⟩
    refine ⟨⟨_, _, rfl, ?_, fun y member => (List.eq_of_mem_replicate member) ▸ one.1⟩, ?_⟩
    · rintro n member
      cases length with
      | none => cases member
      | some m => cases Option.mem_some_iff.mp member; simp
    · refine ⟨by simp, ?_, all _⟩
      unfold CapacityFits
      omega
  | .node tag fields scalars, h => by
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨tagFits, arity⟩, area⟩, bounds⟩, ok⟩ := h
    have all := samples_have strings ok
    refine ⟨⟨_, _, rfl, all.1, zeros bounds⟩, tagFits, ?_, by simpa using area, all.2.1⟩
    rw [all.2.2]
    exact arity
  | .either left right, h => by
    have one := sample_has strings (shape := left) (by simpa [good] using h)
    exact ⟨.inl one.1, one.2⟩

/-- The samples of checked fields have their shapes, fit and are as many. -/
theorem samples_have (strings : List Nat) : ∀ {shapes : List Shape}, allGood shapes = true →
    HasAll strings shapes (samples shapes) ∧ Answer.AllFit (samples shapes) ∧
      (samples shapes).length = shapes.length
  | [], _ => ⟨rfl, trivial, rfl⟩
  | shape :: shapes, h => by
    simp only [allGood, Bool.and_eq_true] at h
    have head := sample_has strings h.1.2
    have rest := samples_have strings h.2
    exact ⟨⟨_, _, rfl, head.1, rest.1⟩, ⟨head.1.boxed h.1.1, head.2, rest.2.1⟩, by
      simp [samples, rest.2.2]⟩

end

end Shape

end CertiLean.Source.Model
