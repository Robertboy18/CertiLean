/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.ByteHash.Helper

/-!
# The two calls of the byte hash

Lean 4.37.0, runtime/object.cpp:2599–2603 and 2762–2764.
The string size includes its trailing NUL. The byte-array size is
already the hash length. The getters and the shared hash function
are internal Clight calls in both rows.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteHash

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr CType noAttr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (bytePointer sizeTemp object size straight Shape defined t1 t2 t3)

local notation "cName" => LP64ClightContext.sourceIdentifier

inductive Buffer
  | text
  | bytes

namespace Buffer

def shape : Buffer → Shape
  | .text => .string
  | .bytes => .sarray

def base : Buffer → Nat
  | .text => 32
  | .bytes => 24

def count : Buffer → Nat → Nat
  | .text, n => n + 1
  | .bytes, n => n

def cType : Buffer → CType
  | .text => ObjectBody.char
  | .bytes => uint8Type

def symbol : Buffer → _root_.String
  | .text => "lean_string_hash"
  | .bytes => "lean_byte_array_hash"

def sizeName : Buffer → _root_.String
  | .text => "lean_string_size"
  | .bytes => "lean_sarray_size"

def pointerName : Buffer → _root_.String
  | .text => "lean_string_cstr"
  | .bytes => "lean_sarray_cptr"

def length : Buffer → Expr
  | .text => .binary .sub (sizeTemp t1) one size
  | .bytes => sizeTemp t1

def source : Buffer → Expr
  | .text => .cast (.tempVariable t2 (.pointer ObjectBody.char noAttr)) bytePointer
  | .bytes => .tempVariable t2 bytePointer

def code (k : Buffer) : Code :=
  let arg := Expr.variable (cName "obj") object
  let getSize := k.shape.word "m_size"
  let getData := k.shape.cptr k.cType
  { symbol := k.symbol
    function := straight size [(cName "obj", object)]
      [⟨t1, cName k.sizeName, getSize, [arg]⟩,
       ⟨t2, cName k.pointerName, getData, [arg]⟩,
       ⟨t3, cName "hash_str", function, [k.length, k.source, .constInt 11 signedIntType]⟩]
      (sizeTemp t3)
    callees := [defined k.shape.castName k.shape.cast, defined k.sizeName getSize,
      defined k.pointerName getData, defined "hash_str" function]
    fields := [⟨cName k.shape.struct, cName "m_size", 8, .full⟩,
      ⟨cName k.shape.struct, cName "m_data", k.base, .full⟩] }

variable {p : CheckedProgram} {rt : Runtime.Interface} {m : Memory.State}
  {v : Reader} {t : TempEnvironment (clightModel p rt)} {block : Block}

theorem length_eval (k : Buffer) {n : Nat}
    (read : t t1 = some (.long (UInt64.ofNat (k.count n)))) :
    HasValue p rt m v t k.length (.long (UInt64.ofNat n)) := by
  cases k with
  | text => exact .binary (.temporary read) (.int 1 _) (ObjectBody.size_sub n)
  | bytes => exact .temporary read

theorem source_eval (k : Buffer)
    (read : t t2 = some (cursor block k.base)) :
    HasValue p rt m v t k.source (cursor block k.base) := by
  cases k with
  | text => exact .cast (.temporary read) (fun _ => rfl)
  | bytes => exact .temporary read

/-- The actual C arguments, with unsigned seed 11. For strings, only
the last NUL is excluded. Earlier zero bytes are part of the input. -/
theorem reads (k : Buffer) {xs : List UInt8}
    (within : k.code.In p) (valid : m.validBlock block)
    (load : m.load .int64 block 8 = some (.long (UInt64.ofNat (k.count xs.length))))
    (region : Region m block k.base xs) :
    Reads p rt m k.code.function [.pointer block Offset.zero] (.long (hashBytes xs 11)) := by
  have cast := within.callee (.head _)
  have length := k.shape.word_reads (runtime := rt) (memory := m) (field := "m_size")
    (byte := 8) within.nodup cast (within.offsets _ (.head _)) rfl valid load
  have addr : Reads p rt m (k.shape.cptr k.cType) [.pointer block Offset.zero]
      (cursor block k.base) := by
    have read := k.shape.cptr_reads (runtime := rt) (memory := m) k.cType within.nodup
      cast (within.offsets _ (.tail _ (.head _))) block
    cases k <;> exact read
  have nType : k.length.typeOf = size := by cases k <;> rfl
  have pType : k.source.typeOf = bytePointer := by cases k <;> rfl
  exact .of_body (show [cName "obj"].Nodup from by decide +kernel) rfl rfl
    ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .sequence <| .sequence <| .next <|
    .call ⟨within.nodup, within.callee (.tail _ (.head _)), by cases k <;> decide +kernel⟩
      (.cons (.first ObjectBody.object_same) (fun _ => rfl) .nil) length <| .next <|
    .call ⟨within.nodup, within.callee (.tail _ (.tail _ (.head _))), by cases k <;> decide +kernel⟩
      (.cons (.first ObjectBody.object_same) (fun _ => rfl) .nil) addr <| .next <|
    .call ⟨within.nodup, within.callee (.tail _ (.tail _ (.tail _ (.head _)))), by cases k <;> decide +kernel⟩
      (.cons (k.length_eval (n := xs.length) rfl) (fun _ => by rw [nType]; rfl)
        (.cons (k.source_eval (block := block) rfl) (fun _ => by rw [pType]; rfl)
          (.cons (.int 11 _) (fun _ => rfl) .nil)))
      (helper region valid 11) <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => rfl

end Buffer
end CertiLean.Tactic.Header.Inline.ByteHash
