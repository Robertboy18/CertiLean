/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.MixedTrees
public import CertiLean.Simulation.Concrete.Data.ScalarProjLet

/-! # Reading a mixed constructor from final memory

The object fields are projections of full images. The unboxed value
is read from the scalar area at the byte offset past those fields.
-/

@[expose] public section
namespace CertiLean.EndToEnd.Written
open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.Source.Claim CertiLean.EmitC

universe u v w

/-- An unboxed value identifiable by its little-endian bytes. -/
structure Slot (S : Type u) where
  scalar : S → CertiLean.Runtime.Scalar
  bytes : S → List UInt8
  size : Nat
  width : ∀ s, (bytes s).length = size
  stored : ∀ s, CertiLean.Runtime.Scalar.storedBytes? .little (scalar s) = some (bytes s)
  unique : ∀ a b, bytes a = bytes b → a = b

/-- A value with an injective one-byte encoding. -/
def Slot.byte {S : Type u} (f : S → UInt8) (inj : Function.Injective f) : Slot S where
  scalar s := .uint8 (f s)
  bytes s := [f s]
  size := 1
  width _ := rfl
  stored _ := rfl
  unique _ _ h := inj (List.cons.inj h).1

def Slot.u8 : Slot UInt8 := .byte id fun _ _ h => h

def Slot.bool : Slot Bool := .byte (fun b => if b then 1 else 0) (by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction)

def Slot.u16 : Slot UInt16 where
  scalar := .uint16
  bytes x := [x.toUInt8, (x >>> 8).toUInt8]
  size := 2
  width _ := rfl
  stored _ := rfl
  unique x y h := by
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    simp [← UInt8.toNat_inj, Nat.shiftRight_eq_div_pow] at h
    apply UInt16.toNat_inj.1
    omega

def Slot.u32 : Slot UInt32 where
  scalar := .uint32
  bytes x := [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]
  size := 4
  width _ := rfl
  stored _ := rfl
  unique x y h := by
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    simp [← UInt8.toNat_inj, Nat.shiftRight_eq_div_pow] at h
    apply UInt32.toNat_inj.1
    omega

section Initial
open CertiLean.Runtime

variable {world : BlockAllocation} {m : Memory.State}

/-- Every input image has empty word and scalar areas. No assumption
about initialized scalar bytes in the caller is needed. -/
private theorem listReady {xs : List Image}
    (step : ∀ i ∈ xs, ∀ s, ScalarHeapReady world s m → ScalarHeapReady world (i.tree.layout s).1 m)
    (s : State) (init : ScalarHeapReady world s m) :
    ScalarHeapReady world (ArgumentTree.layoutAll s (xs.map Image.tree)).1 m := by
  induction xs generalizing s with
  | nil => exact init
  | cons x xs ih =>
    have first := step x List.mem_cons_self s init
    exact ih (fun i h => step i (List.mem_cons_of_mem x h)) _ first

private theorem oneReady {i : Image} {n : Nat} (fit : i.Buildable n)
    (s : State) (init : ScalarHeapReady world s m) : ScalarHeapReady world (i.tree.layout s).1 m := by
  induction n generalizing i s with
  | zero => cases fit
  | succ n ih =>
    cases i with
    | tagged => rw [Image.tree, ArgumentTree.layout]; exact init
    | ctor tag xs =>
      obtain ⟨_, each⟩ := fit
      have ok := listReady (fun i h => ih (each i h)) s init
      let out := ArgumentTree.layoutAll s (xs.map Image.tree)
      let info := Image.treeInfo tag xs.length
      rw [Image.tree, ArgumentTree.layout]
      intro a o fs words bytes found payload
      by_cases fresh : a = out.1.next
      · subst fresh
        have lookup : (out.1.allocateConstructor info out.2).1.heap out.1.next = some o := found
        rw [State.allocateConstructor_lookup] at lookup
        cases lookup
        simp [HeapObject.initialConstructor, info, Image.treeInfo] at payload
        obtain ⟨-, rfl, rfl⟩ := payload
        exact ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
      · have old : out.1.heap a = some o :=
          (State.allocate_preserves_lookup out.1 (HeapObject.initialConstructor info out.2)
            a fresh).symm.trans found
        exact ok a o fs words bytes old payload

/-- Reading the full scalar heap holds initially, without a new precondition on calls. -/
theorem initial {program : CheckedProgram} {roots : List RootImage} {state : State}
    {args : List CertiLean.Runtime.Value}
    (layout : InitialLayout program ((rootImages roots).map Image.tree) state args) :
    ScalarHeapReady world state m := by
  obtain ⟨_, _, alloc, objects, _, worldInit, laid⟩ := layout
  have init : ScalarHeapReady world (GroundStatics.initialSourceOf alloc.sourceNext objects) m := by
    intro a o fs ws bs found
    by_cases ha : a < alloc.sourceNext
    · obtain ⟨_, mem, _⟩ := worldInit.2.2.2.2.2.2 a ha
      contradiction
    · simp [GroundStatics.initialSourceOf, ha] at found
  have read := listReady (xs := rootImages roots) (fun i h => by
    obtain ⟨_, fit⟩ := rootImages_fit roots i h
    exact oneReady fit) _ init
  rw [laid] at read
  exact read

end Initial

/-- The exact object fields and scalar bytes read from the returned reference. -/
def SourceRead (tag : Nat) (images : List Image) (bytes : List UInt8)
    (s : CertiLean.Runtime.State) (v : CertiLean.Runtime.Value) : Prop :=
  ∃ address object fields n, v = .heap address ∧ s.heap address = some object ∧
    object.header.tag = tag ∧ object.payload = .constructor fields [] bytes ∧
    fields.length = images.length ∧ Image.readAll (Image.read? n s) fields = some images

/-- Byte reads at the returned pointer, with no intervening word fields. -/
def Bytes (count : Nat) (bytes : List UInt8) (m : Memory.State) (v : Value) : Prop :=
  ∃ block, v = .pointer block Offset.zero ∧
    ∀ (j : Nat) (byte : UInt8), bytes[j]? = some byte →
      m.load .int8Unsigned block (Int.ofNat (8 + 8 * count + j)) = some (.int byte.toUInt32)

/-- Transport all fields, including the scalar bytes. The block in both
parts of the conclusion is fixed by the same returned pointer. -/
theorem SourceRead.transport {tag : Nat} {images : List Image} {bytes : List UInt8}
    {s : CertiLean.Runtime.State} {v : CertiLean.Runtime.Value}
    {world : BlockAllocation} {m : Memory.State} {reserved : Block → Prop} {w : Value}
    (read : SourceRead tag images bytes s v)
    (related : AllocationStateRelation dispatcherIds reserved world s m)
    (data : ScalarHeapReady world s m) (value : world.ValueRelation v w) :
    (∃ n, Image.Holds dispatcherIds n m (.ctor tag images) w) ∧ Bytes images.length bytes m w := by
  obtain ⟨a, o, fields, n, rfl, found, rfl, payload, len, all⟩ := read
  have block := related.constructors a o fields [] bytes found payload
  have scalars := data a o fields [] bytes found payload
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp value
  constructor
  · refine ⟨n + 1, _, rfl, block.layout.validBlock, block.layout.tagFits, block.layout.tagRead, ?_⟩
    intro j i hit
    obtain ⟨v, member, seen⟩ := Image.readAll_getElem? all j i hit
    obtain ⟨target, targetRelated, targetRead⟩ := block.layout.objectFieldRead j v member
    exact ⟨target, targetRead, Image.holds_of_read related n v i target seen
      ⟨targetRelated, block.objectFieldsAllocated j v member⟩⟩
  · rw [← len]
    exact ⟨_, rfl, scalars.scalarRead⟩

variable {A : Type u} {S : Type v} {B : Type w}

/-- The decoder allows any source fields whose physical representations
are observed. It imposes no equality to the source function's result. -/
def Represents (tag : Nat) (fields : ConstructorFields A) (slot : Slot S) (pack : A → S → B)
    (m : Memory.State) (w : Value) (b : B) : Prop :=
  ∃ n ys a z, Image.Holds dispatcherIds n m (.ctor tag ys) w ∧ fields.rep a ys ∧
    Bytes fields.images.length (slot.bytes z) m w ∧ pack a z = b

theorem Bytes.unique {count : Nat} {m : Memory.State} {w : Value} {slot : Slot S}
    {a b : S} (x : Bytes count (slot.bytes a) m w) (y : Bytes count (slot.bytes b) m w) :
    a = b := by
  obtain ⟨_, rfl, xs⟩ := x
  obtain ⟨_, eq, ys⟩ := y
  cases eq
  apply slot.unique
  refine List.ext_getElem ((slot.width a).trans (slot.width b).symm) fun j ha hb => ?_
  have same := (xs j _ (List.getElem?_eq_getElem ha)).symm.trans
    (ys j _ (List.getElem?_eq_getElem hb))
  exact UInt8.toUInt32_inj.1 (Value.int.inj (Option.some.inj same))

/-- Every admissible decoding yields the source value. -/
theorem exactly (tag : Nat) (fields : ConstructorFields A) (slot : Slot S) (z : S)
    (pack : A → S → B) (result : B) (agree : pack fields.value z = result)
    {m : Memory.State} {w : Value}
    (held : (∃ n, Image.Holds dispatcherIds n m (.ctor tag fields.images) w) ∧
      Bytes fields.images.length (slot.bytes z) m w)
    (b : B) : Represents tag fields slot pack m w b ↔ b = result := by
  obtain ⟨⟨_, h⟩, bytes⟩ := held
  constructor
  · rintro ⟨_, ys, a, scalar, also, rep, seen, rfl⟩
    obtain ⟨_, rfl⟩ := h.pos
    obtain ⟨_, rfl⟩ := also.pos
    rw [fields.unique (Image.Holds.ctor_ctor h also).2 rep, Bytes.unique seen bytes, agree]
  · rintro rfl
    exact ⟨_, _, _, _, h, fields.given, bytes, agree⟩

end CertiLean.EndToEnd.Written
