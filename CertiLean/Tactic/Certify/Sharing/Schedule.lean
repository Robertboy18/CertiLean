/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Sharing.Program

/-!
# Interning graphs and preserving opaque children

The sequence below follows Lean v4.37.0 runtime/sharecommon.cpp:60–289.
Slots 0–2 hold tc, s and a, 3–6 the borrowed methods, 7–8 the owned
map and set. Slots 9–14 are temporary. From 16 on, fresh registers
hold worklist entries. Constructors and object arrays may add work.
A leaf copy and a completed parent both call the same save procedure.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Sharing

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge
open CertiLean.Source.Model (Answer)

namespace Code

/-- Read one constructor field. -/
def get (obj field dst : Nat) : Instruction := ⟨.field field, [obj], dst⟩

/-- Acquire an owned argument, leaving the borrowed word intact. -/
def inc (i : Nat) : Instruction := ⟨.retain 1, [i], 11⟩

/-- Release the owned reference after its last use. -/
def dec (i : Nat) : Instruction := ⟨.release, [i], 11⟩

/-- Borrow the four factory closures and take the old state's two fields. -/
def unpack : List Instruction :=
  [get 0 1 3, get 0 2 4, get 0 3 5, get 0 4 6, get 1 0 7, inc 7, get 1 1 8, inc 8, dec 1]

/-- A two-argument closure application, including its function operand. -/
def apply₂ (f x y dst : Nat) : Instruction :=
  ⟨.apply ⟨2, by decide, by decide⟩, [f, x, y], dst⟩

/-- Both lookup operations borrow the method, dictionary and key.
The returned Option belongs to the caller. -/
def find (method dict key : Nat) : List Instruction :=
  [inc method, inc dict, inc key, apply₂ method dict key 10]

/-- A replacement consumes the previous map and both arguments. -/
def insert (key value : Nat) : List Instruction :=
  [inc 4, ⟨.apply ⟨3, by decide, by decide⟩, [4, 7, key, value], 7⟩]

/-- The Option was none. A successful projection requires a heap word instead. -/
def absent : Instruction := ⟨.immediate 0, [10], 11⟩

/-- The head inspected before a possible map lookup. -/
inductive Head where
  | node (tag arity : Nat) (area : List UInt8)
  | record (arity : Nat)
  | special (kind : CertiLean.Runtime.SpecialTag)

/-- Read a tag and check that the object enters the worklist path. -/
def inspect (head : Head) (i : Nat) : Instruction :=
  match head with
  | .node tag arity area => ⟨.node tag arity area, [i], i⟩
  | .record arity => ⟨.record arity, [i], i⟩
  | .special kind => ⟨.visit kind, [i], i⟩

/-- The returning branches of push_child. A hit retrieves the map's
representative before releasing the Option. -/
inductive Probe where
  | tagged (n : Nat)
  | skip (kind : CertiLean.Runtime.SpecialTag)
  | hit (head : Head)
  | miss (head : Head)

/-- Save the child or its representative in the destination slot. -/
def push (src dst : Nat) : Probe → List Instruction
  | .tagged n => [⟨.immediate n, [src], dst⟩]
  | .skip kind => [⟨.skip kind, [src], dst⟩]
  | .hit h => [inspect h src] ++ find 3 7 src ++ [get 10 0 dst, dec 10]
  | .miss h => [inspect h src] ++ find 3 7 src ++ [absent]

/-- A container determines its read offsets and the kind of copy. -/
inductive Container where
  | node (tag : Nat) (area : List UInt8)
  | record (tag : Nat) (words : List UInt64) (area : List UInt8)
  | array

/-- The length must agree with the number of probes. -/
def Container.check (a n : Nat) : Container → Instruction
  | .node tag area => inspect (.node tag n area) a
  | .record .. => inspect (.record n) a
  | .array => ⟨.array n, [a], a⟩

/-- Constructor fields start at offset 8 and array slots at offset 24. -/
def Container.read (a i next : Nat) : Container → Instruction
  | .node .. | .record .. => get a i next
  | .array => ⟨.element i, [a], next⟩

/-- Scan fields from left to right. The newest miss is visited first. -/
def scan (container : Container) (a : Nat) : List Probe → Nat → Nat → List Instruction × List Nat
  | [], _, _ => ([], [])
  | p :: ps, index, next =>
    let (rest, pending) := scan container a ps (index + 1) (next + 1)
    (container.read a index next :: (push next next p ++ rest),
      match p with | .miss _ => pending ++ [next] | _ => pending)

/-- Reuse an interned object, or add the copy to the set and twice to
the map. The three references acquired here are observable on aliases. -/
def save (a : Nat) (found : Bool) : List Instruction :=
  find 5 8 14 ++
    if found then [dec 14, get 10 0 14, inc 14, dec 10, inc a] ++ insert a 14
    else [absent, inc a, ⟨.retain 3, [14], 11⟩, inc 6, apply₂ 6 8 14 8] ++
      insert a 14 ++ insert 14 14

/-- At runtime/sharecommon.cpp:219–245 the constructor tag, size and
scalar span are read after the calls for the children. Recheck the
parent at that point. An array instead uses its saved size and children.
Each field contributes one reference, including repeated children. -/
def copyAt (a : Nat) (container : Container) (n next : Nat) : List Instruction :=
  let fields := List.range n
  let children := fields.map (next + ·)
  let make : List Instruction := match container with
    | .node tag area => [inspect (.node tag n area) a,
        ⟨.allocate (.node tag (fields.map .argument) area), children, 14⟩]
    | .record tag words area => [⟨.construct tag words area, a :: children, 14⟩]
    | .array => [⟨.allocate (.array n (fields.map .argument)), children, 14⟩]
  make ++ children.map inc

/-- A root copy reads its parent from register 2. -/
def copy (container : Container) (n next : Nat) : List Instruction :=
  copyAt 2 container n next

/-- A finite execution of the worklist. A parent with missing children
remains on the stack until all its fields have been looked up again. -/
inductive Walk : List Nat → Nat → List Instruction → Prop
  | done {next} : Walk [] next []
  | retry {a stack next container probes visits visit pending}
      (children : scan container a probes 0 next = (visit, pending))
      (miss : pending ≠ [])
      (rest : Walk (pending ++ a :: stack) (next + probes.length) visits) :
      Walk (a :: stack) next
        (container.check a probes.length :: (visit ++ visits))
  | saveNode {a stack next container probes visits visit} (found : Bool)
      (children : scan container a probes 0 next = (visit, []))
      (rest : Walk stack (next + probes.length) visits) :
      Walk (a :: stack) next
        (container.check a probes.length ::
          (visit ++ copyAt a container probes.length next ++ save a found ++ visits))
  | bytes {a stack next visits} (data : List UInt8) (found : Bool)
      (rest : Walk stack next visits) :
      Walk (a :: stack) next
        ([⟨.bytes data, [a], a⟩, ⟨.allocate (.bytes data.length data), [], 14⟩] ++
          save a found ++ visits)
  | number {a stack next visits} (i : Int) (found : Bool)
      (rest : Walk stack next visits) :
      Walk (a :: stack) next
        (⟨.number i, [a], 14⟩ :: (save a found ++ visits))
  | text {a stack next visits} (t : String) (found : Bool)
      (rest : Walk stack next visits) :
      Walk (a :: stack) next
        ([⟨.text t, [a], a⟩, ⟨.allocate (.text t), [], 14⟩] ++ save a found ++ visits)
  | scalarArray {a stack next visits} (width size : Nat) (bytes : List UInt8) (found : Bool)
      (rest : Walk stack next visits) :
      Walk (a :: stack) next
        (⟨.scalarArray width size bytes, [a], 14⟩ :: (save a found ++ visits))

/-- The root retains a cached object before releasing its input. After
a worklist traversal the final lookup retains before releasing the Option. -/
inductive Root : List Instruction → Prop
  | tagged (n : Nat) : Root (push 2 9 (.tagged n) ++ [inc 9, dec 2])
  | skip (kind : CertiLean.Runtime.SpecialTag) : Root (push 2 9 (.skip kind) ++ [inc 9, dec 2])
  | hit (head : Head) : Root (push 2 9 (.hit head) ++ [inc 9, dec 2])
  | miss (head : Head) {visits} (walk : Walk [2] 16 visits) :
      Root (push 2 9 (.miss head) ++ visits ++ find 3 7 2 ++
        [get 10 0 9, inc 9, dec 10, dec 2])

/-- mk_pair always owns both of its fields. -/
def pair : Answer := .node 0 [.argument 0, .argument 1] []

/-- Pack the two dictionaries as one fresh state. The caller finally
packs the representative with this state in a second fresh pair. -/
def body (root : List Instruction) : List Instruction :=
  unpack ++ root ++ [⟨.allocate pair, [7, 8], 13⟩]

end Code

end CertiLean.CompCert.V318.Concrete.Runtime.Sharing
