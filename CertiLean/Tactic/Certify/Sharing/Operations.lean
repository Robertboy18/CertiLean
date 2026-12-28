/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Sharing.Program
public import CertiLean.Tactic.Certify.Built.Bytes
public import CertiLean.Simulation.Concrete.Heap.TableKeeping

/-!
# Source steps and independent memory operations

A retained word stays in its original register. Factory calls use the
ordinary closure application relation and the fixed arity of lean_apply_n.
Both sides allocate the same fresh shape with the same shared fields.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Sharing

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge
open CertiLean.Source.Model (Answer)

open CertiLean.Runtime (State SpecialTag)
open CertiLean.Source.Model (intObject)

/-- These are exactly the six heap kinds excluded by push_child in
runtime/sharecommon.cpp:125–132. In particular LeanReserved is absent. -/
def Excluded : SpecialTag → Prop
  | .thunk | .task | .ref | .external | .closure | .promise => True
  | _ => False

/-- These four special objects enter the map and worklist. Reserved
objects are unreachable in the runtime. -/
def Interned : SpecialTag → Prop
  | .array | .scalarArray | .string | .mpz => True
  | _ => False

/-- The state changes of a source operation. The four factory methods
are actual closures. Their executions can change the heap. -/
inductive SourceOp (apply : CheckedTable.Application) : Action SourceValue State
  | skip {s : State} {addr obj kind}
      (lookup : s.heap addr = some obj)
      (other : ¬ ∃ fields words area, obj.payload = .constructor fields words area)
      (allowed : Excluded kind) (tag : obj.header.tag = kind.encode) :
      SourceOp apply (.skip kind) [.heap addr] s s (.heap addr)
  | visit {s : State} {addr obj kind}
      (lookup : s.heap addr = some obj)
      (other : ¬ ∃ fields words area, obj.payload = .constructor fields words area)
      (allowed : Interned kind) (tag : obj.header.tag = kind.encode) :
      SourceOp apply (.visit kind) [.heap addr] s s (.heap addr)
  | array {s : State} {addr obj n c xs}
      (lookup : s.heap addr = some obj) (shape : obj.payload = .array n c xs) :
      SourceOp apply (.array n) [.heap addr] s s (.heap addr)
  | element {s : State} {addr obj n c xs i x}
      (lookup : s.heap addr = some obj) (shape : obj.payload = .array n c xs)
      (inside : i < n) (get : xs[i]? = some x) :
      SourceOp apply (.element i) [.heap addr] s s x
  | bytes {s : State} {addr obj c} {data : List UInt8}
      (lookup : s.heap addr = some obj)
      (shape : obj.payload = .scalarArray 1 data.length c data) :
      SourceOp apply (.bytes data) [.heap addr] s s (.heap addr)
  | number {s : State} {addr obj i}
      (lookup : s.heap addr = some obj) (shape : obj.payload = .mpz i) :
      SourceOp apply (.number i) [.heap addr] s (s.allocate (intObject i)).1 (.heap s.next)
  | node {s : State} {addr obj fields area}
      (lookup : s.heap addr = some obj)
      (shape : obj.payload = .constructor fields [] area)
      (tag : obj.header.tag ≤ RuntimeLimits.lean64.maxCtorTag)
      (arity : obj.header.other = fields.length) (aligned : area.length % 8 = 0) :
      SourceOp apply (.node obj.header.tag fields.length area) [.heap addr] s s (.heap addr)
  | field {s : State} {addr obj fields words bytes i value}
      (lookup : s.heap addr = some obj)
      (shape : obj.payload = .constructor fields words bytes)
      (get : fields[i]? = some value) :
      SourceOp apply (.field i) [.heap addr] s s value
  | retain {s t v} {n : USize} (small : n ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX)
      (step : CertiLean.Runtime.Increment v n.toNat true false s t) :
      SourceOp apply (.retain n) [v] s t (.tagged 0)
  | release {s t v} (object : v.IsObject) (step : CertiLean.Runtime.SynchronousRelease [v] s [] t) :
      SourceOp apply .release [v] s t (.tagged 0)
  | applyFn {f args s t v} {arity : ClosureApplicationHeaderClight.FixedArity}
      (len : arity.value = args.length) (run : apply f args s t v) :
      SourceOp apply (.apply arity) (f :: args) s t v
  | allocate {s : State} {x : Answer} {args : List SourceValue} (fits : x.Fits)
      (objects : ∀ i ∈ x.kept, (args.getD i (.tagged 0)).IsObject) :
      SourceOp apply (.allocate x) args s (x.run args s).1 (x.run args s).2
  | immediate {s n} : SourceOp apply (.immediate n) [.tagged n] s s (.tagged n)

/-- A scalar copy owns exactly the occupied elements, without the spare
capacity of the original. -/
def scalarObject (width size : Nat) (bytes : List UInt8) : CertiLean.Runtime.HeapObject :=
  ⟨⟨.singleThreaded 1, 248, width⟩, .scalarArray width size size bytes⟩

/-- The scalar span follows the object fields, with the USize words first. -/
def layout (tag fields : Nat) (words : List UInt64) (area : List UInt8) :
    Lean.Compiler.LCNF.CtorInfo :=
  ⟨.anonymous, tag, fields, words.length, area.length⟩

/-- Only object fields are replaced by their representatives. -/
def recordObject (tag : Nat) (fields : List SourceValue) (words : List UInt64)
    (area : List UInt8) : CertiLean.Runtime.HeapObject :=
  constructorWith (layout tag fields.length words area) fields words area

/-- Full constructor reads and copies, plus returning branches for
strings and scalar arrays. The byte-array branch uses SourceOp. -/
inductive ExtendedOp (apply : CheckedTable.Application) : Action SourceValue State
  | basic {op xs s t v} (step : SourceOp apply op xs s t v) :
      ExtendedOp apply op xs s t v
  | record {s : State} {addr obj fields words area}
      (lookup : s.heap addr = some obj)
      (shape : obj.payload = .constructor fields words area)
      (tag : obj.header.tag ≤ RuntimeLimits.lean64.maxCtorTag)
      (arity : obj.header.other = fields.length) :
      ExtendedOp apply (.record fields.length) [.heap addr] s s (.heap addr)
  | construct {s : State} {addr obj old words area} {fields : List SourceValue}
      (lookup : s.heap addr = some obj)
      (shape : obj.payload = .constructor old words area)
      (arity : obj.header.other = fields.length) (length : old.length = fields.length)
      (aligned : area.length % 8 = 0)
      (ready : CtorReady RuntimeLimits.lean64 (layout obj.header.tag fields.length words area))
      (objects : CertiLean.Runtime.allObjectValues fields) :
      ExtendedOp apply (.construct obj.header.tag words area) (.heap addr :: fields) s
        (s.allocate (recordObject obj.header.tag fields words area)).1 (.heap s.next)
  | text {s : State} {addr obj c} {t : String}
      (lookup : s.heap addr = some obj)
      (shape : obj.payload = .string (t.utf8ByteSize + 1) c t.length
        (CertiLean.Runtime.stringRuntimeBytes t)) :
      ExtendedOp apply (.text t) [.heap addr] s s (.heap addr)
  | scalarArray {s : State} {addr obj width size cap} {bytes : List UInt8}
      (lookup : s.heap addr = some obj) (shape : obj.payload = .scalarArray width size cap bytes)
      (other : width ≠ 1) (small : width < 128) (bound : size < UInt64.size)
      (length : bytes.length = width * size) (fits : 24 + width * size < 2 ^ 64) :
      ExtendedOp apply (.scalarArray width size bytes) [.heap addr] s
        (s.allocate (scalarObject width size bytes)).1 (.heap s.next)

/-- The conditional increment does nothing on an immediate word. -/
def Retained (n : USize) (m : Memory.State) (word : Value) (out : Memory.State) : Prop :=
  (Contract.IsTaggedWord word ∧ out = m) ∨
  ∃ b, word = .pointer b .zero ∧ RefCountRuntimeLayer.IncrementMemory m b n out

/-- On the target, object fields are loaded from their actual offsets.
Allocation can place new blocks in any order allowed by the answer contract. -/
inductive TargetOp (ids : ProjectionHeaderClight.Identifiers) (ghost : MpzGhost)
    (rt : Runtime.Interface) : Action Value Memory.State
  | skip {m b kind} (allowed : Excluded kind)
      (read : HeaderTagRelation m b kind.encode) :
      TargetOp ids ghost rt (.skip kind) [.pointer b .zero] m m (.pointer b .zero)
  | visit {m b kind} (allowed : Interned kind)
      (read : HeaderTagRelation m b kind.encode) :
      TargetOp ids ghost rt (.visit kind) [.pointer b .zero] m m (.pointer b .zero)
  | array {m b n c} (read : Source.Claim.ArrayFields m b n c) :
      TargetOp ids ghost rt (.array n) [.pointer b .zero] m m (.pointer b .zero)
  | element {m : Memory.State} {b i word}
      (read : m.load .int64 b (Int.ofNat (Source.Claim.arrayDataOffset + 8 * i)) = some word) :
      TargetOp ids ghost rt (.element i) [.pointer b .zero] m m word
  | bytes {m b c data} (header : ByteSpace m b c)
      (read : Source.Claim.byteArrayRep.holds m data (.pointer b .zero)) :
      TargetOp ids ghost rt (.bytes data) [.pointer b .zero] m m (.pointer b .zero)
  | text {m b t}
      (read : Source.Claim.stringObjectRep.holds m t (.pointer b .zero)) :
      TargetOp ids ghost rt (.text t) [.pointer b .zero] m m (.pointer b .zero)
  | scalarArray {m b width size cap out} {bytes : List UInt8}
      (small : width < 128) (bound : size < UInt64.size) (length : bytes.length = width * size)
      (fits : 24 + width * size < 2 ^ 64)
      (read : ScalarContents (.scalarArray width size cap bytes) m b)
      (new : ObjectAllocationMemory m out)
      (count : DecRef.CountAt out m.nextBlock .zero 1)
      (write : out.validAccess .int32 m.nextBlock 0 .writable = true)
      (copied : ScalarContents (.scalarArray width size size bytes) out m.nextBlock) :
      TargetOp ids ghost rt (.scalarArray width size bytes) [.pointer b .zero] m out
        (.pointer m.nextBlock .zero)
  | number {m b i word t} (read : ghost.mpzOf m b = some i)
      (new : Contract.Allocates ghost m i word t) :
      TargetOp ids ghost rt (.number i) [.pointer b .zero] m t word
  | node {m : Memory.State} {b refs tag fields} {area : List UInt8}
      (kind : tag ≤ RuntimeLimits.lean64.maxCtorTag)
      (read : ConstructorHeaderRelation ⟨refs, tag, fields⟩ fields 0 area.length m b)
      (aligned : area.length % 8 = 0)
      (copy : ∀ i byte, area[i]? = some byte →
        m.load .int8Unsigned b (Int.ofNat (8 + 8 * fields + i)) = some (.int byte.toUInt32)) :
      TargetOp ids ghost rt (.node tag fields area) [.pointer b .zero] m m (.pointer b .zero)
  | record {m b refs tag fields words area}
      (kind : tag ≤ RuntimeLimits.lean64.maxCtorTag)
      (read : ConstructorHeaderRelation ⟨refs, tag, fields⟩ fields words area m b) :
      TargetOp ids ghost rt (.record fields) [.pointer b .zero] m m (.pointer b .zero)
  | construct {m : Memory.State} {b refs tag} {fields : List Value}
      {words : List UInt64} {area : List UInt8} {allocated finalWords finalBytes out}
      (read : ConstructorHeaderRelation ⟨refs, tag, fields.length⟩ fields.length
        words.length area.length m b)
      (aligned : area.length % 8 = 0)
      (wordRead : ∀ i word, words[i]? = some word →
        m.load .int64 b (Int.ofNat (8 + 8 * (fields.length + i))) = some (.long word))
      (byteRead : ∀ i byte, area[i]? = some byte →
        m.load .int8Unsigned b (Int.ofNat (8 + 8 * (fields.length + words.length) + i)) =
          some (.int byte.toUInt32))
      (ready : CtorReady RuntimeLimits.lean64 (layout tag fields.length words area))
      (fresh : ConstructorAllocationMemory m allocated tag fields.length words.length area.length)
      (copied : ScalarInitRun CompositeEnvironment.empty m.nextBlock fields.length
        (fun _ => none) (fun _ => none)
        (storeObjectFields m.nextBlock 0 fields allocated) finalWords finalBytes out)
      (wordSet : ∀ i word, words[i]? = some word → finalWords (fields.length + i) = some word)
      (byteSet : ∀ i byte, area[i]? = some byte →
        finalBytes (8 + 8 * (fields.length + words.length) + i) = some byte) :
      TargetOp ids ghost rt (.construct tag words area) (.pointer b .zero :: fields)
        m out (.pointer m.nextBlock .zero)
  | field {m b i value}
      (read : Memory.dereference ids.objectPointerType m b
        (Layout.constructorObjectFieldOffset i) .full value) :
      TargetOp ids ghost rt (.field i) [.pointer b .zero] m m value
  | retain {m t n word} (step : Retained n m word t) :
      TargetOp ids ghost rt (.retain n) [word] m t (.long (taggedWord 0))
  | release {m t word} (step : Contract.DecrementWord m word t) :
      TargetOp ids ghost rt .release [word] m t (.long (taggedWord 0))
  | applyFn {args m t v arity}
      (run : rt.externalCall (ClosureApplicationRuntimeLayer.applyExternal
        LP64ClightContext.context arity) args m rt.emptyTrace v t) :
      TargetOp ids ghost rt (.apply arity) args m t v
  | allocate {m t args x v} (made : Contract.Returned ghost args x m v t) :
      TargetOp ids ghost rt (.allocate x) args m t v
  | immediate {m n} :
      TargetOp ids ghost rt (.immediate n) [.long (taggedWord n)] m m (.long (taggedWord n))

/-- Every individual operation respects the two source invariants. -/
theorem SourceOp.keeps {p : CertiLean.Runtime.Primitives} (safe : p.KeepsInPlace)
    {op args s t v} (step : SourceOp p.applyClosure op args s t v) :
    s.KeepsCounted t ∧ s.KeepsConstructors t := by
  cases step with
  | skip | visit | array | element | bytes | node | field | immediate =>
    exact ⟨.refl _, State.keepsConstructors_law.refl _⟩
  | @number s _ _ i _ _ =>
    have step := State.TableStep.allocate s (intObject i) (by intro eq; cases eq)
    exact ⟨step.keepsCounted, step.keepsConstructors⟩
  | retain _ inc =>
    exact ⟨inc.keepsCounted, (State.TableStep.increment inc).keepsConstructors⟩
  | release _ dec => exact ⟨dec.keepsCounted, State.keepsConstructors_law.release dec⟩
  | applyFn _ app => exact ⟨safe.counted.applyClosure app, safe.constructors.applyClosure app⟩
  | @allocate s x args _ _ =>
    have frame := (Answer.frame args x s).2
    exact ⟨frame.keepsCounted, frame.keepsConstructors⟩

/-- Additional operations read the existing object or allocate a fresh
one. They never write a pre-existing field. -/
theorem ExtendedOp.keeps {p : CertiLean.Runtime.Primitives} (safe : p.KeepsInPlace)
    {op args s t v} (step : ExtendedOp p.applyClosure op args s t v) :
    s.KeepsCounted t ∧ s.KeepsConstructors t := by
  cases step with
  | basic basic => exact basic.keeps safe
  | @construct s _ obj _ words area fields _ _ _ _ _ _ _ =>
    have step := State.TableStep.allocate s (recordObject obj.header.tag fields words area)
      (by intro eq; cases eq)
    exact ⟨step.keepsCounted, step.keepsConstructors⟩
  | text | record => exact ⟨.refl _, State.keepsConstructors_law.refl _⟩
  | @scalarArray s _ _ w n _ data _ _ _ _ _ _ _ =>
    have step := State.TableStep.allocate s (scalarObject w n data) (by intro eq; cases eq)
    exact ⟨step.keepsCounted, step.keepsConstructors⟩

/-- Propagate the frame common to the individual instructions. -/
theorem Run.keepsOf {action : Action SourceValue State}
    (each : ∀ ⦃op args s t v⦄, action op args s t v → s.KeepsCounted t ∧ s.KeepsConstructors t)
    {instructions r s out t} (steps : Run action instructions r s out t) :
    s.KeepsCounted t ∧ s.KeepsConstructors t := by
  induction steps with
  | done => exact ⟨.refl _, State.keepsConstructors_law.refl _⟩
  | step first _ last =>
    obtain ⟨counts, ctors⟩ := each first
    exact ⟨counts.trans last.1, State.keepsConstructors_law.trans ctors last.2⟩

/-- Composition preserves the caller's locals and the facts used for in-place updates. -/
theorem Run.keeps {p : CertiLean.Runtime.Primitives} (safe : p.KeepsInPlace)
    {instructions r s out t} (steps : Run (SourceOp p.applyClosure) instructions r s out t) :
    s.KeepsCounted t ∧ s.KeepsConstructors t :=
  steps.keepsOf fun _ _ _ _ _ op => op.keeps safe

end CertiLean.CompCert.V318.Concrete.Runtime.Sharing
