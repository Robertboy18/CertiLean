/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Array.Held
public import CertiLean.Contract.Byte.ArrayReserve
public import CertiLean.Contract.ExternalPart
public import CertiLean.Contract.Scalar.Export
public import CertiLean.Contract.Share
public import CertiLean.Contract.String.Area
public import CertiLean.Simulation.Concrete.Heap.Header.Heap
public import CertiLean.Simulation.Contract.BigSizeToInt
public import CertiLean.Source.Claim.ForeignOp

/-! # The contract of a foreign call that only allocates its answer

`foreignEntry gives c` is the contract of one row of `Source.Model.foreignCalls`. It is the source step of
the row (`Source.Model.ForeignCall.StepWith`) said of C memory, in two parts:

* `Called`: the arguments spell the inputs (`Spells`), the answer is one that the row allows, and `w` is
  the memory after the changes of the counts: one more reference to each string that the answer shares
  (`IncrementWords`), the release of each owned argument (`DecrementWords`), and the thread-shared counts of
  what a new task or the event loop takes over (`MarkRun`).
* `Returned`: what the call leaves. Every block of `w` is unchanged, and the memory shows the answer
  (`Made`), each new object in a block of its own that `w` does not have.

**The order of the allocations is open.** `Returned` does not say which block an object gets, whether a
parent comes before its children, or how many other blocks the function allocates. `lean_io_metadata`,
for example, allocates the record before the times that it points to (src/runtime/io.cpp:1149-1169). So the model
has many calls with one answer. They are one part of the contract (`AnswerCalls`), and the runtime needs one of them.

**So is the C++ object of a new handle.** An answer has the class of a new lock or file, and the contract asks
for a pointer to some C++ object. While a lock is alive, `lean_io_basemutex_new` cannot return another one with
the same pointer (src/runtime/mutex.cpp:25-27). An answer that named the pointer would then be none that the
function can return from every memory. Nothing that a claim is about reads the pointer.

An answer is a tree of new objects, each in a block of its own. A function that returned one new object at
two places of its result would have no call with this answer: such sharing is not modeled.

**What a claim asks of the runtime.** For each answer of `gives.has`, and from each memory where the model has a call
with these inputs and this answer (`Called`), the runtime has some call that returns the answer (`CanGive`,
`includesOf_foreign`). At a ghost with the frame law (`MpzGhost.Framed`) the contract asks for exactly this
(`includesOf_foreign_iff` in `Contract.CanonicalAnswer`).

`Called` asks more than that the arguments spell the inputs: the answer has the declared result type and sizes that
fit in memory, the row allows it, the counts can change as the row says, and there is room for new big numbers.
Where one of these fails, nothing is asked of the runtime. So a string can be an answer of `gives.has` for a
function that returns a scalar, and the runtime needs no call for it.

The runtime may have more calls than those. At the largest relation of answers that it can give (`ownAnswers`, in
`Contract.Others`) every runtime meets the contract (`includesOf_ownAnswers`). That relation is defined by what the
contract asks of the runtime, so it also has answers that the function never returns, wherever the model has no call
with them.

The changes of the counts are net: the C code may take and give back references on the way. A call that
writes a block from before the call is no call of the contract. So what the runtime keeps from one call to
the next (the state of a lock, the buffer of a file, the cancel flag of the task that runs, the heartbeats of
the thread) is not in the memory of the model. An object that no pointer reaches is left out.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.Source.Model (Answer ForeignAnswers ForeignCall ForeignParam IntSmall Shape intPayload)
open CertiLean.Source.Claim
  (ArrayFields ArraySlots ArrayWritable byteArrayRep stringObjectRep stringRep)
open CertiLean.EmitC

mutual

/-- The memory spells a tree at a word. A constructor (lean.h:218-221) has its tag, its fields from
byte 8 on and its scalar bytes after them, an array its size, capacity and slots (lean.h:224-229). An
answer cannot be read as a handle: a handle is an argument of its own kind. No function reads a task or a
promise. -/
def Spells (ghost : MpzGhost) (m : Memory.State) : Answer → Value → Prop
  | .argument _, _ | .external .., _ | .task _, _ | .promise _, _ => False
  | .scalar x, v => v = EndToEnd.scalarValue x
  | .tagged n, v => v = .long (taggedWord n)
  | .integer i, v => if IntSmall i then v = .long (taggedWord (intPayload i)) else
      ∃ b, v = .pointer b Offset.zero ∧ ghost.mpzOf m b = some i
  | .natural n, v => ghost.natOf m v = some n
  | .text t, v => stringObjectRep.holds m t v
  | .bytes _ data, v => byteArrayRep.holds m data v
  | .node tag xs area, v => ∃ b vs, v = .pointer b Offset.zero ∧ HeaderTagRelation m b tag ∧
      (∀ i w, vs[i]? = some w → m.load .int64 b (Int.ofNat (8 + 8 * i)) = some w) ∧
      (∀ i byte, area[i]? = some byte →
        m.load .int8Unsigned b (Int.ofNat (8 + 8 * xs.length + i)) = some (.int byte.toUInt32)) ∧
      SpellsAll ghost m xs vs
  | .array _ xs, v => ∃ b capacity vs, v = .pointer b Offset.zero ∧
      ArrayFields m b vs.length capacity ∧ ArraySlots m b vs ∧ SpellsAll ghost m xs vs

/-- The memory spells the trees at the words, one by one. -/
def SpellsAll (ghost : MpzGhost) (m : Memory.State) : List Answer → List Value → Prop
  | [], [] => True
  | x :: xs, v :: vs => Spells ghost m x v ∧ SpellsAll ghost m xs vs
  | _, _ => False

end

/-- The word of an argument is one of its declared type, and the function reads `x` there. A handle
is a pointer to an external object, and `x` has its class. At a word that goes to a new task the contract
asks nothing (`.tagged 0`), or that it points to a task without a value (`.tagged 1`): `MarkRun` asks that it
is an object. A borrowed task has its header, and `x` says whether it has a value. One of the words `m_value` and
`m_imp` of a task is null and the other is not (lean.h:313-342). An object that the function releases or gives to
the event loop is in a constructor with the tag 0 or 1. -/
def ReadsParam (ghost : MpzGhost) (m : Memory.State) : ForeignParam → Value → Answer → Prop
  | .erased, _, _ => False
  | .scalar kind count, v, x => ∃ n < count, v = EndToEnd.scalarValue (kind.of n) ∧ x = .scalar (kind.of n)
  | .borrowed shape, v, x | .owned shape, v, x => shape.Has [] x ∧ Spells ghost m x v
  | .borrowedData layouts, v, x => ForeignParam.hasLayout layouts x = true ∧
      (∃ shape : Shape, shape.Has [] x) ∧ Spells ghost m x v
  | .handle shared, v, x => ∃ b cls, v = .pointer b Offset.zero ∧
      HeaderTagRelation m b CertiLean.Runtime.SpecialTag.external.encode ∧ ExternalAt m b cls ∧
      x = .external cls shared
  | .given, v, x => x = .tagged 0 ∨ x = .tagged 1 ∧ ∃ b data, v = .pointer b Offset.zero ∧ SpecialHeader .task m b ∧
      m.load .int64 b 8 = some (.long 0) ∧ m.load .int64 b 16 = some data ∧ data ≠ .long 0
  | .sent shape, v, x => ∃ y, (x = .node 0 [y] [] ∨ x = .node 1 [y] []) ∧ shape.Has [] y ∧ Spells ghost m y v
  | .task, v, x => ∃ b word data, v = .pointer b Offset.zero ∧ SpecialHeader .task m b ∧
      m.load .int64 b 8 = some word ∧ m.load .int64 b 16 = some data ∧
      (word = .long 0 ∧ data ≠ .long 0 ∧ x = .tagged 0 ∨ word ≠ .long 0 ∧ data = .long 0 ∧ x = .tagged 2)

/-- The words of the arguments, for the parameters that the C function has. -/
def ReadsParams (ghost : MpzGhost) (m : Memory.State) :
    List ForeignParam → List Value → List Answer → Prop
  | [], args, inputs => args = [] ∧ inputs = []
  | p :: ps, args, inputs => ∃ v rest x later, args = v :: rest ∧ inputs = x :: later ∧
      ReadsParam ghost m p v x ∧ ReadsParams ghost m ps rest later

/-- One more reference to each word in turn (`lean_inc`, lean.h:748). -/
def IncrementWords : List Value → Memory.State → Memory.State → Prop
  | [], m, u => u = m
  | v :: vs, m, u => ∃ t, IncrementWord m v t ∧ IncrementWords vs t u

/-- The release of each word in turn (`lean_dec`, lean.h:750). -/
def DecrementWords : List Value → Memory.State → Memory.State → Prop
  | [], m, u => u = m
  | v :: vs, m, u => ∃ t, DecrementWord m v t ∧ DecrementWords vs t u

/-! ## The new objects of an answer -/

/-- The count of the object at `b` is `rc`, and the program can change it. -/
structure CountWord (m : Memory.State) (b : Block) (rc : Int32) : Prop where
  count : DecRef.CountAt m b Offset.zero rc
  writable : m.validAccess .int32 b 0 .writable = true

/-- A new big number (`lean_alloc_mpz`). The ghost reads its value. -/
structure NumberBlock (ghost : MpzGhost) (m : Memory.State) (b : Block) (i : Int) : Prop where
  count : CountWord m b 1
  number : ghost.mpzOf m b = some i

/-- A new string (`lean_mk_string_unchecked`), with no room beyond its NUL. -/
structure TextBlock (m : Memory.State) (b : Block) (s : String) : Prop where
  count : CountWord m b 1
  text : stringRep.holds m s (.pointer b Offset.zero)
  area : StringArea m b (s.utf8ByteSize + 1)
  header : SpecialHeader .string m b

/-- A new byte array (`lean_alloc_sarray`) with its capacity. -/
structure BytesBlock (m : Memory.State) (b : Block) (capacity : Nat) (data : List UInt8) : Prop where
  buffer : ByteWrite.Buffer m b capacity 1
  bytes : byteArrayRep.holds m data (.pointer b Offset.zero)

/-- A new constructor object (`lean_alloc_ctor`, lean.h:864) with these words in its fields
(`lean_ctor_set`, lean.h:888) and these scalar bytes after them. -/
structure NodeBlock (m : Memory.State) (b : Block) (tag : Nat) (vs : List Value) (area : List UInt8) :
    Prop where
  header : ConstructorHeaderRelation ⟨.singleThreaded 1, tag, vs.length⟩ vs.length 0 area.length m b
  fields : ∀ i w, vs[i]? = some w → m.load .int64 b (Int.ofNat (8 + 8 * i)) = some w
  area : ∀ i byte, area[i]? = some byte →
    m.load .int8Unsigned b (Int.ofNat (8 + 8 * vs.length + i)) = some (.int byte.toUInt32)

/-- A new array (`lean_alloc_array`) with its capacity and these words in its slots. -/
structure SlotsBlock (m : Memory.State) (b : Block) (capacity : Nat) (vs : List Value) : Prop where
  count : CountWord m b 1
  fields : ArrayFields m b vs.length capacity
  slots : ArraySlots m b vs
  writable : ArrayWritable m b capacity
  header : SpecialHeader .array m b

/-- A new external object of the class (`lean_alloc_external`, lean.h:1659-1665), with any C++ object. A
handle of the event loop has an atomic count (`lean_mark_mt`), the word -1 in place of 1. `free` takes the
block (`frees`), also at a class whose finalizer the model does not have. -/
structure ExternalBlock (m : Memory.State) (b : Block) (cls : Nat) (shared : Bool) : Prop where
  count : CountWord m b (if shared then -1 else 1)
  tag : HeaderTagRelation m b CertiLean.Runtime.SpecialTag.external.encode
  frees : (m.mallocFree b).isSome = true
  words : ExternalAt m b cls
  header : CertiLean.Runtime.PlainClass cls → SpecialHeader .external m b

/-- A new task that has no value yet, with the count word `count`. The count is atomic from the start
(`lean_set_task_header`, object.cpp:1183). `m_value` is null (object.cpp:1194, 1344) and `m_imp` is not
(`alloc_task_imp`, object.cpp:753, 1195, 1345). The task manager writes both later (`resolve_core`,
object.cpp:948). What `m_imp` points to is not in the memory of the model. -/
structure TaskStart (m : Memory.State) (b : Block) (count : Int32) : Prop where
  count : CountWord m b count
  header : SpecialHeader .task m b
  empty : m.load .int64 b 8 = some (.long 0)
  data : ∃ data, m.load .int64 b 16 = some data ∧ data ≠ .long 0
  value : m.validAccess .int64 b 8 .writable = true
  implementation : m.validAccess .int64 b 16 .writable = true

/-- A new promise of the task at `task` (`lean_promise_new`, object.cpp:1347-1349): an object that holds the task
(`m_result`, lean.h:346). One of the event loop has an atomic count (`mk_mt_promise`, uv/util.h:76), the word -1 in
place of 1. -/
structure PromiseStart (m : Memory.State) (b task : Block) (shared : Bool) : Prop where
  count : CountWord m b (if shared then -1 else 1)
  header : SpecialHeader .promise m b
  result : m.load .int64 b 8 = some (.pointer task Offset.zero)

mutual

/-- **The memory `m` shows the answer `x` at the word `v`**, on the arguments `args`. The list has the block
of each new object of `x`, children first and from left to right, as the source step allocates them. It says
nothing of the order in which the C code did. -/
inductive Made (ghost : MpzGhost) (args : List Value) (m : Memory.State) :
    Answer → List Block → Value → Prop
  | argument {i} : Made ghost args m (.argument i) [] (args.getD i (.long (taggedWord 0)))
  | scalar {x} : Made ghost args m (.scalar x) [] (EndToEnd.scalarValue x)
  | tagged {n} : Made ghost args m (.tagged n) [] (.long (taggedWord n))
  | small {i} (h : IntSmall i) : Made ghost args m (.integer i) [] (.long (taggedWord (intPayload i)))
  | big {i b} (h : ¬ IntSmall i) (made : NumberBlock ghost m b i) :
      Made ghost args m (.integer i) [b] (.pointer b Offset.zero)
  | word {n} (h : n < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64) :
      Made ghost args m (.natural n) [] (.long (taggedWord n))
  | number {n b} (h : ¬ n < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
      (made : NumberBlock ghost m b n) : Made ghost args m (.natural n) [b] (.pointer b Offset.zero)
  | text {s b} (made : TextBlock m b s) : Made ghost args m (.text s) [b] (.pointer b Offset.zero)
  | bytes {capacity data b} (made : BytesBlock m b capacity data) :
      Made ghost args m (.bytes capacity data) [b] (.pointer b Offset.zero)
  | node {tag xs area bs vs b} (children : MadeAll ghost args m xs bs vs)
      (made : NodeBlock m b tag vs area) :
      Made ghost args m (.node tag xs area) (bs ++ [b]) (.pointer b Offset.zero)
  | array {capacity xs bs vs b} (children : MadeAll ghost args m xs bs vs)
      (made : SlotsBlock m b capacity vs) :
      Made ghost args m (.array capacity xs) (bs ++ [b]) (.pointer b Offset.zero)
  | external {cls shared b} (made : ExternalBlock m b cls shared) :
      Made ghost args m (.external cls shared) [b] (.pointer b Offset.zero)
  /-- A task that the task manager keeps alive has a reference more (object.cpp:1196-1197). -/
  | task {kept b} (made : TaskStart m b (if kept then -2 else -1)) :
      Made ghost args m (.task kept) [b] (.pointer b Offset.zero)
  | promise {shared t b} (task : TaskStart m t (-1)) (made : PromiseStart m b t shared) :
      Made ghost args m (.promise shared) [t, b] (.pointer b Offset.zero)

/-- The memory shows the answers of a list, one by one. -/
inductive MadeAll (ghost : MpzGhost) (args : List Value) (m : Memory.State) :
    List Answer → List Block → List Value → Prop
  | nil : MadeAll ghost args m [] [] []
  | cons {x xs bs cs v vs} (head : Made ghost args m x bs v) (tail : MadeAll ghost args m xs cs vs) :
      MadeAll ghost args m (x :: xs) (bs ++ cs) (v :: vs)

end

/-! ## The contract -/

/-- The C type of a result: that of its unboxed scalar, or `lean_object *`. -/
def answerType : Shape → Clight.CType
  | .scalar kind _ => ScalarExport.type kind
  | _ => RuntimeHeaderClight.objectPointerType LP64ClightContext.context

/-- The C type of a parameter. -/
def paramType : ForeignParam → Clight.CType
  | .scalar kind _ => ScalarExport.type kind
  | _ => RuntimeHeaderClight.objectPointerType LP64ClightContext.context

/-- The C name and the C types of a row. They say nothing of its answers. The types are those with which the C
code of a module declares the function. Lean declares a parameter of type `Int32` or `Int64` as the unsigned
number of the same width, and the runtime defines two functions with the signed one there: `lean_uv_os_setpriority`
(uv/system.cpp:334) and `lean_uv_tcp_listen` (uv/tcp.cpp:364). -/
def foreignSpec (c : ForeignCall) : RuntimeHeaderClight.ExternalSpec :=
  ⟨c.symbol, c.visible.map paramType, answerType c.result⟩

/-- Every memory with the blocks of `m` has room for a new big number. It is a fact about the ghost: one
that reads a number only in some memories has no new number in the others. -/
def Roomy (ghost : MpzGhost) (m : Memory.State) : Prop :=
  ∀ later : Memory.State, m.nextBlock.toNat ≤ later.nextBlock.toNat →
    ∀ i, ∃ v out, Allocates ghost later i v out

/-- **A call of a row that can have the answer `x`**: the function reads the inputs at arguments of the
declared types, the declared result type and the conditions of the row allow the answer, and `w` is the
memory `m` with a reference more to each string that the answer shares, without the owned arguments, and
with thread-shared counts at what a new task or the event loop takes over. -/
structure Called (ghost : MpzGhost) (c : ForeignCall) (inputs : List Answer) (x : Answer)
    (args : List Value) (m w : Memory.State) : Prop where
  reads : ReadsParams ghost m c.visible args inputs
  typed : c.result.Has c.strings x
  narrow : c.Narrow inputs x
  fits : x.Fits
  counts : ∃ u d, IncrementWords (x.kept.map (args.getD · (.long (taggedWord 0)))) m u ∧
    DecrementWords (c.released inputs args) u d ∧ MarkRun (c.given inputs args) d w
  room : Roomy ghost w

/-- The blocks are new since the memory `w`, and no two of them are equal. -/
structure NewBlocks (w out : Memory.State) (bs : List Block) : Prop where
  distinct : bs.Nodup
  new : ∀ b ∈ bs, ¬ w.validBlock b ∧ out.validBlock b

/-- **The call returns the answer `x`** at the word `v` in the memory `out`: every block of `w` is
unchanged, and each new object of the answer has a new block of its own. -/
structure Returned (ghost : MpzGhost) (args : List Value) (x : Answer) (w : Memory.State) (v : Value)
    (out : Memory.State) : Prop where
  kept : w.PreservesExistingBlocks out
  made : ∃ bs, NewBlocks w out bs ∧ Made ghost args out x bs v

/-- The calls of a row that read the inputs and return the answer `x`. -/
def AnswerCalls (c : ForeignCall) (inputs : List Answer) (x : Answer) : Outcomes := fun ghost args m v out =>
  ∃ w, Called ghost c inputs x args m w ∧ Returned ghost args x w v out

/-- **The contract of a row** at `gives`: it has the calls that return an answer of `gives.has` on what the function
reads. The calls with one answer are one part, so a runtime that meets the contract has some call with each answer.
Lean 4.37.0, src/runtime; the docstring of `Source.Model.foreignCalls` has the line of each function. The
emitted module declares the function itself, and one without C parameters as `T f();`. -/
def foreignEntry (gives : ForeignAnswers) (c : ForeignCall) : Entry where
  spec := foreignSpec c
  rule ghost args m v out := ∃ inputs x, gives.has c inputs x ∧ AnswerCalls c inputs x ghost args m v out
  convention := if c.visible.isEmpty then ToClight.unprototypedCallingConvention
    else Clight.defaultCallingConvention
  parts part := ∃ inputs x, gives.has c inputs x ∧ part = AnswerCalls c inputs x

/-- The calls of a runtime. -/
def runsOf (runtime : Runtime.Interface) (c : ForeignCall) (args : List Value) (m : Memory.State)
    (v : Value) (out : Memory.State) : Prop :=
  runtime.externalCall (foreignEntry .none c).external args m runtime.emptyTrace v out

/-- **What a claim asks of the runtime for the answer `x` on the inputs `inputs`**: from every memory where the
model has a call with these inputs and this answer (`Called`), the function has some call that returns the
answer.

This is a condition on the runtime at the calls of the model. It does not say that there is one. Where the model
has no such call the condition is empty, and every answer meets it. That is so for an answer of another type
than the declared result, for one that the row excludes (`ForeignCall.Narrow`), and for every answer at a ghost
that has no room for new numbers (`Roomy`).

The memory is that of the model. State of the runtime outside of it, such as a file or a lock, is no argument
of a call. So an answer that the function returns in some such state is one. `Std.BaseMutex.tryLock` returns
`true` for a free lock and `false` for a held one, and both are answers at every handle of a lock. An answer
that depends on the memory beyond the inputs is none: a runtime that keeps the lock in a block of this memory
has no call with `true` where the block says that the lock is held. A new handle of a class is an answer from
every memory, since the function chooses its block and its C++ object. -/
def CanGive (runtime : Runtime.Interface) (ghost : MpzGhost) (c : ForeignCall) (inputs : List Answer)
    (x : Answer) : Prop :=
  ∀ args m w, Called ghost c inputs x args m w →
    ∃ v out, runsOf runtime c args m v out ∧ Returned ghost args x w v out

/-- **A runtime meets the contracts of the foreign calls at the answers that it can give.** -/
theorem includesOf_foreign {gives : ForeignAnswers} {runtime : Runtime.Interface} {ghost : MpzGhost}
    {cs : List ForeignCall} (can : ∀ c ∈ cs, ∀ inputs x, gives.has c inputs x → CanGive runtime ghost c inputs x) :
    ContractLayer.IncludesOf (cs.map (foreignEntry gives)) runtime ghost := by
  refine ⟨fun member part is args m _ _ _ inside => ?_⟩
  obtain ⟨c, listed, rfl⟩ := List.mem_map.mp member
  obtain ⟨inputs, x, given, rfl⟩ := is
  obtain ⟨w, called, -⟩ := inside
  obtain ⟨v, out, run, returned⟩ := can c listed inputs x given args m w called
  exact ⟨v, out, ⟨inputs, x, given, w, called, returned⟩, ⟨w, called, returned⟩, run⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
