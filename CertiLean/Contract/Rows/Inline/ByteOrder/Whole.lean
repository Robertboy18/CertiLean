/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.ByteOrder.Window
public import CertiLean.Contract.Rows.Inline.ByteHash.Text

/-!
# Whole-buffer comparisons

The C wrappers project the size and data members of both objects.
String sizes include a trailing NUL that the wrapper subtracts.
The cast to unsigned bytes is part of the portable `memcmp` lowering.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteOrder

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Ident CType noAttr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ByteHash (Buffer)
open ObjectBody (bytePointer arg1 arg2 object size)

local notation "cName" => LP64ClightContext.sourceIdentifier

def member (k : Buffer) (arg : Expr) (name : _root_.String) (type : CType) : Expr :=
  .field (.dereference (.cast arg k.shape.pointer) k.shape.type) (cName name) type

def bytes (k : Buffer) (arg : Expr) : Expr :=
  .cast (member k arg "m_data" (.array k.cType 0 noAttr)) bytePointer

def length (k : Buffer) (arg : Expr) : Expr :=
  let n := member k arg "m_size" size
  match k with
  | .text => .binary .sub n (.constInt 1 signedIntType) size
  | .bytes => n

def parameters : List (Ident × CType) := [(cName "a1", object), (cName "a2", object)]

def whole (k : Buffer) (q : Reply) (name : _root_.String) : Code where
  symbol := name
  function := q.function parameters (bytes k arg1) (bytes k arg2) (length k arg1) (length k arg2)
  fields := [⟨cName k.shape.struct, cName "m_data", k.base, .full⟩,
    ⟨cName k.shape.struct, cName "m_size", 8, .full⟩]

variable {p : CheckedProgram} {rt : Runtime.Interface} {m : Memory.State}
    {v : Reader} {a b : Block} {xs ys : List UInt8} {k : Buffer}
    {q : Reply} {name : _root_.String}

/-- Both representations use the same unboxed length and comparison loop. -/
structure Whole (k : Buffer) (m : Memory.State) (b : Block) (xs : List UInt8) : Prop where
  window : Window m b k.base xs
  sizeWord : m.load .int64 b 8 = some (.long (UInt64.ofNat (k.count xs.length)))

theorem Whole.input (buf : Whole k m a xs) (within : (whole k q name).In p)
    {id : Ident} (arg : ∀ t, HasValue p rt m v t (.variable id object) (.pointer a Offset.zero)) :
    Input p rt m v (bytes k (.variable id object)) (length k (.variable id object)) xs := by
  refine ⟨_, _, buf.window, ?_, ?_⟩
  · intro t
    cases k <;> exact .cast (.table (.cast (arg t) (fun _ => rfl))
      (within.offsets _ (.head _))) (fun _ => rfl)
  · intro t
    cases k with
    | bytes =>
      exact .field (byte := 8) (.cast (arg t) (fun _ => rfl))
        (within.offsets _ (.tail _ (.head _))) (by decide) rfl buf.window.live buf.sizeWord
    | text =>
      exact .binary (.field (byte := 8) (.cast (arg t) (fun _ => rfl))
        (within.offsets _ (.tail _ (.head _))) (by decide) rfl buf.window.live buf.sizeWord)
        (.int 1 _) (ObjectBody.size_sub _)

theorem Whole.reads (x : Whole k m a xs) (y : Whole k m b ys) (within : (whole k q name).In p) :
    Reads p rt m (whole k q name).function [.pointer a Offset.zero, .pointer b Offset.zero]
      (.int (q.encode (compare xs ys))) := by
  have typed : ∀ par ∈ parameters, ByValueType par.2 := by
    intro par mem
    simp only [parameters, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> constructor
  exact q.reads (by decide +kernel) typed rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩
    (x.input within (fun _ => .first ObjectBody.object_same))
    (y.input within (fun _ => .second (by decide +kernel) ObjectBody.object_same))

theorem Whole.array {x : ByteArray} (h : Utf8Validate.Buffer m b x) :
    Whole .bytes m b x.data.toList := by
  refine ⟨⟨h.live, by simpa [Buffer.base] using h.fits, ?_⟩, by simpa [Buffer.count] using h.sizeWord⟩
  intro i z value
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp value
  simp only [Array.getElem_toList]
  exact h.read i (by simpa using hi)

theorem Whole.string {x : _root_.String} (live : m.validBlock b)
    (h : Source.Claim.stringObjectRep.holds m x (.pointer b Offset.zero)) :
    Whole .text m b x.toByteArray.data.toList := by
  have region := ByteHash.string_region h
  have len : x.toUTF8.data.toList.length = x.utf8ByteSize := by simp
  have load := (ObjectBody.size_load h).1
  rw [← len] at load
  exact ⟨⟨live, region.fits, region.get⟩, load⟩

end CertiLean.Tactic.Header.Inline.ByteOrder
