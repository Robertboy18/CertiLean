/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.ByteOrder.Whole

/-!
# Comparing byte slices of represented strings

In runtime/object.cpp lines 2609–2634 the three offsets and lengths
are tagged. Inline `string_memcmp_core` and project the data member
at the indicated offset on each side. Reads require only byte bounds.
A window may start on a UTF-8 continuation byte or at the end.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteOrder.Slice

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Ident CType)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (ArrayOp)
open CertiLean.Source.Claim (stringObjectRep)
open ObjectBody (bytePointer arg1 arg2 size object)

local notation "cName" => LP64ClightContext.sourceIdentifier

def operation : Reply → ArrayOp
  | .equal => .memcmp
  | .less => .memcmpLt
  | .order => .memcmpCompare

def symbol : Reply → _root_.String
  | .equal => "lean_string_memcmp"
  | .less => "lean_string_memcmp_lt"
  | .order => "lean_string_memcmp_compare"

def params : List (Ident × CType) :=
  parameters ++ [(cName "lstart", object), (cName "rstart", object), (cName "len", object)]

def address (arg : Expr) (index : Ident) : Expr :=
  .binary .add (bytes .text arg) (NatWord.unboxed (.variable index object)) bytePointer

def count : Expr := NatWord.unboxed (.variable (cName "len") object)

def code (q : Reply) : Code where
  symbol := symbol q
  function := q.function params (address arg1 (cName "lstart")) (address arg2 (cName "rstart"))
    count count
  fields := [String.field "m_data" 32]
  dropped := (operation q).dropped

def args (a b : Block) (i j n : Nat) : List Value :=
  [.pointer a Offset.zero, .pointer b Offset.zero, .long (taggedWord i),
    .long (taggedWord j), .long (taggedWord n)]

def reader (a b : Block) (i j n : Nat) : Reader :=
  declaredParameterValue? params (args a b i j n)

abbrev part (s : _root_.String) (i n : Nat) : ByteArray :=
  s.toByteArray.extract i (i + n)

variable {p : CheckedProgram} {rt : Runtime.Interface}
    {m : Memory.State} {v : Reader} {t : TempEnvironment (clightModel p rt)}
    {a b : Block} {x y : _root_.String} {i j n : Nat} {q : Reply}

theorem size_eq (inside : i + n ≤ x.utf8ByteSize) :
    (part x i n).data.toList.length = n := by
  rw [Array.length_toList]
  change (part x i n).size = n
  rw [part, ByteArray.size_extract, Nat.min_eq_left (show i + n ≤ x.toByteArray.size from inside)]
  omega

theorem window (live : m.validBlock a) (holds : stringObjectRep.holds m x (.pointer a Offset.zero))
    (inside : i + n ≤ x.utf8ByteSize) :
    Window m a (32 + i) (part x i n).data.toList := by
  have fit := (ObjectBody.size_load holds).2
  refine ⟨live, by rw [size_eq inside]; omega, ?_⟩
  intro j byte hj
  obtain ⟨before, same⟩ := List.getElem?_eq_some_iff.mp hj
  rw [Array.getElem_toList] at same
  rw [Array.length_toList] at before
  change j < (part x i n).size at before
  change (part x i n)[j] = byte at same
  simp only [part, ByteArray.getElem_extract] at same
  rw [Nat.add_assoc]
  apply ByteHash.unsigned_byte holds
  refine List.getElem?_eq_some_iff.mpr ⟨?_, ?_⟩
  · rw [Array.length_toList]
    change i + j < x.utf8ByteSize
    have len := size_eq inside
    rw [Array.length_toList] at len
    change (part x i n).size = n at len
    omega
  · rw [Array.getElem_toList]
    exact same

theorem unbox {id : Ident} (small : n < Source.Model.bound)
    (arg : HasValue p rt m v t (.variable id object) (.long (taggedWord n))) :
    HasValue p rt m v t (NatWord.unboxed (.variable id object)) (.long (UInt64.ofNat n)) :=
  .binary (.cast arg (fun _ => rfl)) (.int 1 _)
    (fun mem => IsScalarRuntimeLayer.shift_taggedWord p rt mem n small)

theorem input (within : (code q).In p) (live : m.validBlock a)
    (holds : stringObjectRep.holds m x (.pointer a Offset.zero))
    (small : i < Source.Model.bound) (inside : i + n ≤ x.utf8ByteSize)
    {id pos : Ident} (arg : ∀ t, HasValue p rt m v t (.variable id object) (.pointer a Offset.zero))
    (index : ∀ t, HasValue p rt m v t (.variable pos object) (.long (taggedWord i)))
    (sizeWord : ∀ t, HasValue p rt m v t count (.long (UInt64.ofNat n))) :
    Input p rt m v (address (.variable id object) pos) count (part x i n).data.toList := by
  refine ⟨_, _, window live holds inside, ?_, by rw [size_eq inside]; exact sizeWord⟩
  intro t
  have start : HasValue p rt m v t (bytes .text (.variable id object)) (ByteHash.cursor a 32) :=
    .cast (.table (.cast (arg t) (fun _ => rfl)) (within.offsets _ (.head _))) (fun _ => rfl)
  have fit := (ObjectBody.size_load holds).2
  exact .binary start (unbox small (index t)) (fun _ => ByteHash.long_add (by omega))

end CertiLean.Tactic.Header.Inline.ByteOrder.Slice
