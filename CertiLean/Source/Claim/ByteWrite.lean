/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Runtime.RefCount.Leaf
public import CertiLean.Source.Claim.ByteArrayRead
public import CertiLean.Source.Claim.ScalarReserve

import all Init.Meta.Defs
import all Init.Prelude

/-!
# Byte array writes

The source step distinguishes a skipped copy, an exclusive update and a fresh
buffer. A slice may alias the destination when copying preserves its source.
-/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- A byte array read, allocation, push or copy. -/
inductive ByteWriteOp
  | read (op : ByteArrayOp)
  | push
  | copySlice
  | empty
  | getBang
  deriving DecidableEq

namespace ByteWriteOp

/-- The source function of each operation. -/
def name : ByteWriteOp → Name
  | .read op => op.name
  | .getBang => ``ByteArray.get!
  | .empty => ``ByteArray.emptyWithCapacity
  | .push => ``ByteArray.push
  | .copySlice => ``ByteArray.copySlice

/-- The external C function of each operation. -/
def symbol : ByteWriteOp → String
  | .read op => op.symbol
  | .getBang => "lean_byte_array_get"
  | .empty => "lean_mk_empty_byte_array"
  | .push => "lean_byte_array_push"
  | .copySlice => "lean_byte_array_copy_slice"

/-- Both writes pass all their arguments to C. Reads keep their erasure masks. -/
def dropped : ByteWriteOp → List Bool
  | .read op => op.dropped
  | .empty => [false]
  | .getBang | .push => [false, false]
  | .copySlice => [false, false, false, false, false, false]

/-- The writes are distinct from one another and from every read. -/
theorem name_inj {op op' : ByteWriteOp} (same : op.name = op'.name) : op = op' := by
  cases op <;> cases op' <;> first
    | rfl
    | contradiction
    | exact congrArg read (ByteArrayOp.name_inj same)
    | rename_i op; cases op <;> contradiction

/-- Empty allocation, the writes and the complete read table. -/
def all : List ByteWriteOp := .getBang :: .empty :: .push :: .copySlice :: ByteArrayOp.all.map read

/-- The operation table is exhaustive. -/
theorem mem_all (op : ByteWriteOp) : op ∈ all := by
  cases op with
  | getBang | empty | push | copySlice => simp [all]
  | read op => exact .tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem (ByteArrayOp.mem_all op)))))

/-- One byte or a slice of a buffer. The source address and concrete block are
the only parts that differ between the two representations. -/
inductive Edit (α : Type)
  | push (b : UInt8)
  | slice (src : α) (xs : List UInt8) (i j n : Nat) (precise : Bool)

namespace Edit

variable {α β : Type}

/-- The extern selected by the update. -/
def op : Edit α → ByteWriteOp
  | .push _ => .push
  | .slice .. => .copySlice

/-- Translate the source pointer while retaining the offsets and the payload it represents. -/
def map (f : α → β) : Edit α → Edit β
  | .push b => .push b
  | .slice src xs i j n p => .slice (f src) xs i j n p

/-- A slice reads a scalar array at a represented source and uses tagged arguments. -/
def Reads (read : α → List UInt8 → Prop) : Edit α → Prop
  | .push _ => True
  | .slice src xs i j n _ => read src xs ∧ i < bound ∧ j < bound ∧ n < bound

/-- Two views of the same array are safe if the source survives the decrement. -/
def Safe (dst : α) (survives : Prop) : Edit α → Prop
  | .push _ => True
  | .slice src .. => src ≠ dst ∨ survives

/-- The runtime skips allocation and returns the destination before taking the copy branch. -/
def skip : Edit α → Bool
  | .push _ => false
  | .slice _ xs i .. => decide (xs.length < i)

/-- Lean's definition applied to the represented buffers. -/
def sliceBytes (xs ys : List UInt8) (i j n : Nat) (precise : Bool) : List UInt8 :=
  ((ByteArray.mk xs.toArray).copySlice i (ByteArray.mk ys.toArray) j n precise).data.toList

/-- The runtime overwrites the destination at a clamped offset. Lean takes an unclamped
prefix and suffix, giving the same bytes even when either offset lies past the end. -/
theorem slice_bytes (xs ys : List UInt8) (i j n : Nat) (precise : Bool) :
    let copied := (xs.drop i).take n
    let off := min j ys.length
    sliceBytes xs ys i j n precise =
      if i > xs.length then ys else ys.take off ++ copied ++ ys.drop (off + copied.length) := by
  have tail (k : Nat) : (ys.drop k).take (ys.length - k) = ys.drop k := by
    rw [← List.length_drop, List.take_length]
  simp only [sliceBytes, ByteArray.copySlice, Array.toList_append, Array.toList_extract,
    List.extract_eq_take_drop, List.toList_toArray, List.size_toArray, List.drop_zero,
    Nat.sub_zero, Nat.add_sub_cancel_left, List.length_take, List.length_drop, tail]
  split
  · next past =>
    rw [List.drop_eq_nil_of_le (by omega : xs.length ≤ i),
      Nat.sub_eq_zero_of_le (by omega : xs.length ≤ i)]
    simp
  · by_cases within : j ≤ ys.length
    · rw [Nat.min_eq_left within]
    · have past : ys.length ≤ j := by omega
      rw [Nat.min_eq_right past, List.take_of_length_le past, List.take_length,
        List.drop_eq_nil_of_le (as := ys) (i := j + min n (xs.length - i)) (by omega),
        List.drop_eq_nil_of_le (as := ys) (i := ys.length + min n (xs.length - i)) (by omega)]

/-- The runtime writes the larger of the old length and the end of the copied range. -/
theorem slice_length (xs ys : List UInt8) (i j n : Nat) (precise : Bool) :
    (sliceBytes xs ys i j n precise).length =
      max ys.length (min j ys.length + ((xs.drop i).take n).length) := by
  rw [slice_bytes]
  split <;> simp only [List.length_append, List.length_take, List.length_drop] <;> omega

/-- The result of the Lean operations on the initialized prefix of the destination. -/
def result (ys : List UInt8) : Edit α → List UInt8
  | .push b => ys ++ [b]
  | .slice _ xs i j n p => sliceBytes xs ys i j n p

/-- A push appends exactly the new byte in Lean's underlying array. -/
theorem push_bytes (a : ByteArray) (b : UInt8) :
    (Edit.push (α := α) b).result a.data.toList = (a.push b).data.toList := by
  simp [result, ByteArray.push]

/-- A skipped copy has the original destination as its Lean result. -/
theorem skipped {e : Edit α} (past : e.skip = true) (ys : List UInt8) : e.result ys = ys := by
  cases e with
  | push => contradiction
  | slice src xs i j n p =>
    rw [result, slice_bytes, ite_eq_left (of_decide_eq_true past)]

/-- The same branch decision works on source references and encoded machine words.
An exclusive write with room can never alias a live borrowed source. -/
theorem choose {e : Edit α} {dst : α} {survives exclusive : Prop} (size c : Nat)
    (final : exclusive → ¬survives) (safe : e.skip = false → e.Safe dst survives) :
    e.skip = true ∨ e.skip = false ∧
      ((e.Safe dst False ∧ exclusive ∧ size ≤ c) ∨
       (e.Safe dst survives ∧ (¬exclusive ∨ c < size))) := by
  cases active : e.skip with
  | true => exact .inl rfl
  | false =>
    have ok := safe active
    refine .inr ⟨rfl, ?_⟩
    by_cases one : exclusive
    · by_cases room : size ≤ c
      · refine .inl ⟨?_, one, room⟩
        cases e with
        | push => trivial
        | slice => exact Or.imp_right (final one) ok
      · exact .inr ⟨ok, .inr (by omega)⟩
    · exact .inr ⟨ok, .inl one⟩

/-- Only a precise slice requests exact capacity on growth. -/
def exactSize : Edit α → Bool
  | .push _ => false
  | .slice _ _ _ _ _ p => p

/-- Copying with room preserves capacity. Growth doubles the required size
unless the caller asked for the exact minimum. -/
def capacity (e : Edit α) (c : Nat) (ys : List UInt8) : Nat :=
  let size := (e.result ys).length
  if size ≤ c then c else if e.exactSize then size else size * 2

/-- The requested capacity always holds the new prefix. -/
theorem room (e : Edit α) (c : Nat) (ys : List UInt8) :
    (e.result ys).length ≤ e.capacity c ys := by
  simp only [capacity]
  split
  · assumption
  · split <;> omega

/-- The arguments passed by impure LCNF. -/
def arguments (dst : Address) : Edit Address → List Value
  | .push b => [.heap dst, .scalar (.uint8 b)]
  | .slice src _ i j n p =>
    [.heap src, .tagged i, .heap dst, .tagged j, .tagged n, .scalar (.uint8 p.toUInt8)]

end Edit

/-- The fresh object has a single reference and an unmarked width-one header. -/
def buffer (c : Nat) (bytes : List UInt8) : HeapObject :=
  ⟨⟨.singleThreaded 1, SpecialTag.scalarArray.encode, 1⟩, .scalarArray 1 bytes.length c bytes⟩

/-- The payload read by a slice. -/
def Source (s : State) (src : Address) (xs : List UInt8) : Prop :=
  ∃ o c, s.heap src = some o ∧ o.payload = .scalarArray 1 xs.length c xs

/-- The three outcomes of a scalar-array write. Growth and the copy of a shared array
consume the old reference, allocate a fresh destination and initialize its bytes. -/
inductive Apply (e : Edit Address) (s : State) (dst : Address) (o : HeapObject)
    (ys : List UInt8) (c : Nat) : State → Value → Prop
  | skip (past : e.skip = true) : Apply e s dst o ys c s (.heap dst)
  | write (active : e.skip = false) (apart : e.Safe dst False)
      (exclusive : o.header.references = .singleThreaded 1) (room : (e.result ys).length ≤ c) :
      Apply e s dst o ys c (s.replaceObject dst
        { o with payload := .scalarArray 1 (e.result ys).length c (e.result ys) }) (.heap dst)
  | copy {kept : State} (active : e.skip = false)
      (safe : e.Safe dst (¬o.header.references.Final))
      (needed : o.header.references.isExclusive = false ∨ c < (e.result ys).length)
      (fits : Claim.arrayDataOffset + e.capacity c ys < UInt64.size)
      (drop : ReferenceDecrement (.heap dst) 1 true false none s kept) :
      Apply e s dst o ys c
        (kept.allocate (buffer (e.capacity c ys) (e.result ys))).1 (.heap kept.next)

/-- The logical heap fixes all bytes and the old capacity. The destination is unmarked,
so the optional runtime check for nonlinear use cannot abort. -/
def WriteStep (op : ByteWriteOp) (vs : List Value) (s final : State) (v : Value) : Prop :=
  ∃ (e : Edit Address) (dst : Address) (o : HeapObject) (ys : List UInt8) (c : Nat),
    op = e.op ∧ vs = e.arguments dst ∧
    s.heap dst = some o ∧ o.header.other = 1 ∧ o.payload = .scalarArray 1 ys.length c ys ∧
    e.Reads (Source s) ∧ Apply e s dst o ys c final v

/-- A read uses the existing source relation. A write can also allocate or release a buffer. -/
def Step : ByteWriteOp → List Value → State → State → Value → Prop
  | .getBang => fun vs s s' r =>
      ∃ a o n c bytes i, vs = [.heap a, .tagged i] ∧ s.heap a = some o ∧
        o.payload = .scalarArray 1 n c bytes ∧ i < bound ∧ s' = s ∧
        r = .scalar (.uint8 (bytes[i]?.getD 0))
  | .empty => ScalarKind.byte.Reserve
  | .read op => op.Step
  | op => WriteStep op

/-- The output payload is the result of the Lean operation in every branch.
A skipped slice is the identity, including when its destination is shared. -/
theorem Apply.output {e : Edit Address} {s final : State} {dst : Address} {o : HeapObject}
    {ys : List UInt8} {c : Nat} {v : Value} (found : s.heap dst = some o)
    (payload : o.payload = .scalarArray 1 ys.length c ys) (step : Apply e s dst o ys c final v) :
    ∃ a, v = .heap a ∧ Source final a (e.result ys) := by
  cases step with
  | skip past =>
    rw [Edit.skipped past]
    exact ⟨_, rfl, o, c, found, payload⟩
  | write =>
    exact ⟨_, rfl, _, c, Heap.insert_self _ _ _, rfl⟩
  | copy =>
    exact ⟨_, rfl, _, _, State.allocate_lookup _ _, rfl⟩

/-- A represented write with a safe borrow and enough address space always has a source
step. The output address names exactly the bytes computed by the Lean operation. -/
theorem Edit.step {s : State} {dst : Address} {o : HeapObject} {ys : List UInt8} {c : Nat}
    (e : Edit Address) (found : s.heap dst = some o) (mark : o.header.other = 1)
    (payload : o.payload = .scalarArray 1 ys.length c ys)
    (live : o.header.references.Live) (read : e.Reads (Source s))
    (safe : e.skip = false → e.Safe dst (¬o.header.references.Final))
    (fits : Claim.arrayDataOffset + e.capacity c ys < UInt64.size) :
    ∃ final a, Step e.op (e.arguments dst) s final (.heap a) ∧ Source final a (e.result ys) := by
  have action : ∃ final v, Apply e s dst o ys c final v := by
    rcases Edit.choose (exclusive := o.header.references = .singleThreaded 1)
        (e.result ys).length c (by intro h last; apply last; rw [h]; exact .singleThreaded)
        safe with past | ⟨active, ⟨apart, one, room⟩ | ⟨ok, need⟩⟩
    · exact ⟨_, _, .skip past⟩
    · exact ⟨_, _, .write active apart one room⟩
    · have shared : o.header.references.isExclusive = false ∨ c < (e.result ys).length := by
        refine need.imp_left fun ne => ?_
        cases h : o.header.references with
        | singleThreaded k =>
          exact RefCount.isExclusive_singleThreaded_eq_false k (by rintro rfl; contradiction)
        | _ => rfl
      obtain ⟨_, drop⟩ := ReferenceDecrement.leaf_exists (check := true) found
        (by rw [payload]; rfl) live
      exact ⟨_, _, .copy active ok shared fits drop⟩
  obtain ⟨final, v, run⟩ := action
  obtain ⟨a, rfl, result⟩ := run.output found payload
  have write : WriteStep e.op (e.arguments dst) s final (.heap a) :=
    ⟨e, dst, o, ys, c, rfl, rfl, found, mark, payload, read, run⟩
  exact ⟨final, a, by cases e <;> exact write, result⟩

/-- Writes leave the environment of local variables unchanged. -/
private theorem write_reads {op : ByteWriteOp} {vs s s' result}
    (step : op.WriteStep vs s s' result) : ∀ x, s'.read x = s.read x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, action⟩ := step
  cases action with
  | copy _ _ _ _ drop => exact fun x => drop.preserves_read x
  | _ => exact fun _ => rfl

/-- Neither reads nor writes change local variables. -/
theorem Step.reads {op : ByteWriteOp} {vs s s' result} (step : op.Step vs s s' result) :
    ∀ x, s'.read x = s.read x := by
  cases op with
  | read op => exact ByteArrayOp.Step.reads (op := op) step
  | getBang =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
    exact fun _ => rfl
  | empty =>
    obtain ⟨_, _, _, rfl, _⟩ := step
    exact fun _ => rfl
  | push => exact write_reads (op := .push) step
  | copySlice => exact write_reads (op := .copySlice) step

/-- In-place updates preserve the old header. The fresh object has a valid header
and fits its new capacity, and releasing the old reference preserves the other objects. -/
theorem WriteStep.wellFormed {op : ByteWriteOp} {vs s s' result} {limits : RuntimeLimits}
    (valid : State.WellFormed limits s) (step : WriteStep op vs s s' result) :
    State.WellFormed limits s' := by
  obtain ⟨e, dst, o, ys, c, _, _, found, _, payload, _, action⟩ := step
  cases action with
  | skip => exact valid
  | write _ _ _ room =>
    have old := valid.validObjects _ _ found
    rw [HeapObject.Valid, payload] at old
    exact State.replaceObject_wellFormed _ _ _ _ valid found
      ⟨old.1, old.2.1, old.2.2.1, old.2.2.2.1, room, (Nat.one_mul _).symm⟩
  | copy _ _ _ _ drop =>
    apply State.allocate_wellFormed
    · cases drop with
      | genericHeap _ release => exact release.preserves_wellFormed _ _ _ _ valid
    · exact ⟨Nat.zero_lt_succ _, rfl, .inl rfl, by decide, e.room _ _, (Nat.one_mul _).symm⟩

/-- The call table for bodies using both reads and writes. -/
def table : CallTable ByteWriteOp := ⟨name, symbol, dropped, Step, name_inj⟩

end ByteWriteOp
end CertiLean.Source.Model
