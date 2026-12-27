/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Scalar.Write
public import CertiLean.Source.Claim.ScalarPush

/-!
# Appending to a possibly shared scalar array

`lean_sarray_ensure_capacity` grows by copying. With spare capacity,
`lean_sarray_ensure_exclusive` copies only a shared or persistent input.
In a copy the decrement is after the copy and before the element store.
The rule specifies the concrete calls and stores. The appended list is a
conclusion of the proof.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset)
open CertiLean.Source.Model (ScalarKind)

namespace ScalarArray

open CertiLean.Source.Model.ScalarPush (capacity room)

variable {k : ScalarKind} {m temp out : Memory.State} {b dst : Block} {n c : Nat}
  {r : Int32} {xs : List k.Element} {x : k.Element} {v : Value}

/-- The buffer selected by the two capacity and ownership checks, immediately
before the final stores. The copy branch records the release of the old owner. -/
inductive Prepare (k : ScalarKind) (m : Memory.State) (b : Block) (n c : Nat) (r : Int32) :
    Memory.State → Block → Prop where
  | reuse (one : r = 1) (enough : n < c) : Prepare k m b n c r m b
  | move {copied ready} (need : r ≠ 1 ∨ c ≤ n)
      (built : Copy k m b n (capacity (n + 1) c) copied)
      (drop : Dropped copied ready b r) : Prepare k m b n c r ready m.nextBlock

/-- A representable request admits the appropriate concrete prefix. The
release is run against the old block as preserved by the new allocation. -/
theorem prepare (live : m.validBlock b) (buf : Space k m b c r)
    (old : k.rep.holds m xs (.pointer b Offset.zero))
    (fits : arrayDataOffset + k.offset (capacity (xs.length + 1) c) < UInt64.size) :
    ∃ temp dst, Prepare k m b xs.length c r temp dst := by
  by_cases reuse : r = 1 ∧ xs.length < c
  · exact ⟨_, _, .reuse reuse.1 reuse.2⟩
  have need : r ≠ 1 ∨ c ≤ xs.length := by
    by_cases one : r = 1
    · exact .inr (Nat.le_of_not_gt (fun enough => reuse ⟨one, enough⟩))
    · exact .inl one
  obtain ⟨_, copied⟩ := copy live old (Nat.le_of_succ_le (room _ _)) fits
  obtain ⟨_, drop⟩ := (buf.agrees ((copied.result old).2.1.agrees _ live)).release
  exact ⟨_, _, .move need copied drop⟩

/-- At the store the selected block is exclusive and still represents all
the old elements. This also covers the last reference on the growth branch. -/
theorem Prepare.result (before : Prepare k m b xs.length c r temp dst)
    (buf : Space k m b c r) (old : k.rep.holds m xs (.pointer b Offset.zero)) :
    Space k temp dst (capacity (xs.length + 1) c) 1 ∧
    k.rep.holds temp xs (.pointer dst Offset.zero) := by
  cases before with
  | reuse one enough =>
    rw [capacity, ite_eq_left (show xs.length + 1 ≤ c from enough), ← one]
    exact ⟨buf, old⟩
  | move _ copied drop =>
    have fresh : m.nextBlock ≠ b := by
      rintro rfl
      exact (by simp [Memory.State.validBlock] : ¬m.validBlock m.nextBlock) copied.live
    obtain ⟨-, -, layout, data⟩ := copied.result old
    have same := drop.agrees _ fresh
    exact ⟨(space_of_layout layout copied.fits).agrees same, ScalarKind.holds_agrees data same⟩

/-- The store sequence of a push returns the selected destination itself. -/
def Push (k : ScalarKind) (m : Memory.State) (b : Block) (n c : Nat) (r : Int32)
    (x : k.Element) (v : Value) (out : Memory.State) : Prop :=
  ∃ temp dst, Prepare k m b n c r temp dst ∧
    append k temp dst n x = some out ∧ v = .pointer dst Offset.zero

/-- Both runtime branches have a returning execution when the capacity
calculation fits in a machine word. -/
theorem push (live : m.validBlock b) (buf : Space k m b c r)
    (old : k.rep.holds m xs (.pointer b Offset.zero))
    (fits : arrayDataOffset + k.offset (capacity (xs.length + 1) c) < UInt64.size)
    (y : k.Element) : ∃ v out, Push k m b xs.length c r y v out := by
  obtain ⟨_, _, step⟩ := prepare live buf old fits
  obtain ⟨_, stored⟩ := (step.result buf old).1.append_exists (n := xs.length) (room _ _) y
  exact ⟨_, _, _, _, step, stored, rfl⟩

/-- Every allowed run, including a run that copied the input, leaves
exactly the appended list in an exclusive result of the prescribed capacity. -/
theorem Push.result (step : Push k m b xs.length c r x v out)
    (buf : Space k m b c r) (old : k.rep.holds m xs (.pointer b Offset.zero)) :
    ∃ dst, v = .pointer dst Offset.zero ∧ Space k out dst (capacity (xs.length + 1) c) 1 ∧
      k.rep.holds out (xs ++ [x]) (.pointer dst Offset.zero) := by
  obtain ⟨_, _, before, write, rfl⟩ := step
  obtain ⟨storage, data⟩ := before.result buf old
  exact ⟨_, rfl, storage.result (room _ _) data write⟩

/-- The runtime receives the array pointer and the scalar in its native
representation. The operation has no access to unrelated heap objects. -/
def Call (k : ScalarKind) (args : List Value) (m : Memory.State)
    (v : Value) (out : Memory.State) : Prop :=
  ∃ b c r, ∃ xs : List k.Element, ∃ x, args = [.pointer b Offset.zero, k.value x] ∧ m.validBlock b ∧
    xs.length ≤ c ∧ Space k m b c r ∧ k.rep.holds m xs (.pointer b Offset.zero) ∧
    Push k m b xs.length c r x v out

/-- A represented array and a representable capacity give a call of the
contract, with the original elements followed by the scalar argument. -/
theorem push_model (live : m.validBlock b) (buf : Space k m b c r)
    (old : k.rep.holds m xs (.pointer b Offset.zero)) (within : xs.length ≤ c)
    (fits : arrayDataOffset + k.offset (capacity (xs.length + 1) c) < UInt64.size)
    (y : k.Element) :
    ∃ v out, Call k [.pointer b Offset.zero, k.value y] m v out ∧ k.rep.holds out (xs ++ [y]) v := by
  obtain ⟨_, _, step⟩ := push live buf old fits y
  obtain ⟨_, rfl, -, data⟩ := step.result buf old
  exact ⟨_, _, ⟨_, _, _, xs, y, rfl, live, within, buf, old, step⟩, data⟩

/-- The specification also determines the contents when the caller only
knows the represented list, independently of the capacity or reference count. -/
theorem Call.result (old : k.rep.holds m xs (.pointer b Offset.zero))
    (call : Call k [.pointer b Offset.zero, k.value x] m v out) :
    k.rep.holds out (xs ++ [x]) v := by
  obtain ⟨_, _, _, ys, y, same, _, _, buf, data, step⟩ := call
  obtain ⟨ptr, value, -⟩ := (List.cons.inj same).imp id List.cons.inj
  cases (Value.pointer.inj ptr).1
  cases value_injective (k := k) value
  cases k.rep.functional _ _ _ _ old data
  obtain ⟨_, rfl, _, result⟩ := step.result buf old
  exact result

end ScalarArray

/-- `lean_float_array_push` receives an owned object and an unboxed double. -/
def floatArrayPushEntry : Entry where
  spec :=
    let obj := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
    ⟨"lean_float_array_push", [obj, ScalarClight.float64Type], obj⟩
  rule _ := ScalarArray.Call .float

attribute [contract_row "lean_float_array_push" ScalarArray.push_model FloatArray.push] floatArrayPushEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
