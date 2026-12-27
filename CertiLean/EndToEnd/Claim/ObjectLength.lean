/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Claim.Conversion
public import CertiLean.Contract.Rows.Inline.ScalarArrays
public import CertiLean.Contract.Rows.Inline.Strings
import all Init.Data.Array.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.FloatArray.Basic

/-!
# Length fields of Lean objects

The size readers use one word of an object's header. The call relation
allows any memory with a live pointer and the correct field, including
every full object representation. It does not require ownership of the
elements or a particular layout for the rest of the heap.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLean.Source.Claim CertiLean.EndToEnd
open CertiLean.Tactic.Header.NatArithRun
open CertiLean.Runtime.Header.Inline
open ObjectBody

namespace Length
/-- Offset of an object size or string character count in the LP64 header. -/
inductive Slot
  | size
  | length

/-- Only the field read by the body needs to be present. -/
def Slot.byte : Slot → Nat
  | .size => 8
  | .length => 24

/-- A word of a live object, with the caller's argument at offset zero. -/
def At (field : Slot) (m : Memory.State) (args : List Value) (w : UInt64) : Prop :=
  ∃ b, args = [.pointer b .zero] ∧ m.validBlock b ∧
    m.load .int64 b field.byte = some (.long w)

/-- Both header slots are writable in a fresh 32-byte block. No restriction on
the word, the array length or the character set is used to build the memory. -/
theorem exists_at (field : Slot) (w : UInt64) : ∃ m args, At field m args w := by
  let pair := Memory.empty.allocate 0 32
  have writable : pair.1.validAccess .int64 pair.2 field.byte .writable = true := by
    cases field <;> decide +kernel
  obtain ⟨m, put⟩ := pair.1.store_exists_of_validAccess _ _ _ (.long w) writable
  refine ⟨m, _, pair.2, rfl, ?_, ?_⟩
  · simp only [Memory.State.store, writable, ite_true, Option.some.injEq] at put
    subst m
    exact Memory.State.allocate_validBlock_new _ _ _
  · rw [Memory.State.load_store_same put]
    exact congrArg some (Memory.decode_encode_of_canonical (type := .pointer .void {}) rfl trivial)

/-- The chosen program has exactly these functions and the Lean runtime layouts.
The empty alternative is unreachable for a placed row. -/
def program (c : Code) : CheckedProgram :=
  match h : buildCompositeEnvironment
      (ToClight.Objects.composites LP64ClightContext.sourceIdentifier) with
  | .ok env => c.unit _ env h
  | .error _ => c.standalone

/-- Reuse the row's field checks with the concrete program. The call check
depends on the definitions alone, so changing the layouts preserves it. -/
theorem placed {c : Code} (nodup : (c.definitions.map Prod.fst).Nodup)
    (fields : c.placed = true) :
    c.In (program c) ∧ callsClosedCheck (program c) c.internal = c.checked ∧
      DefinedFunctions (program c) c.internal c.function := by
  unfold program
  split
  · next env h =>
    unfold Code.placed at fields
    rw [h] at fields
    rw [Bool.and_eq_true] at fields
    obtain ⟨offsets, sizes⟩ := fields
    refine ⟨⟨nodup, List.Subset.refl _, ?_, ?_⟩, rfl, ?_⟩
    · exact fun f mem => of_decide_eq_true (List.all_eq_true.mp offsets f mem)
    · exact fun f mem => beq_iff_eq.mp (List.all_eq_true.mp sizes f mem)
    · exact ⟨_, List.mem_cons_self, by simp [Code.unit, Code.definitions]⟩
  · next message h =>
    unfold Code.placed at fields
    simp [h] at fields

/-- Represent the input by the part of its object header that the function uses.
Every pointer with that representation is covered. -/
def inputs {A : Type} (p : CheckedProgram) (rt : Interface)
    (field : Slot) (encode : A → UInt64) : Inputs A (ClightCall p rt) where
  Rep x call := At field call.memory call.arguments (encode x)
  covers x := by
    obtain ⟨m, vs, proof⟩ := exists_at field (encode x)
    exact ⟨{ arguments := vs, memory := m, continuation := .stop }, proof⟩

/-- The length projection returns the source result on every represented call,
including when other blocks of the caller contain references to the object. -/
def Computes {A B : Type} (c : Code) (field : Slot) (encode : A → UInt64)
    (out : MemRep B) (f : A → B) : Prop :=
  let p := program c
  let rt := chosenBase p MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem p rt c.function)
    ((inputs p rt field encode).atCalls fun _ _ h => h) (out.outputs p rt) f

/-- A read-only inline function computes its source result when every
represented input yields a read trace. The inputs supply a realization
of each source value. The check of the placed program rules out a
second outcome, including on callers with other live blocks. -/
theorem totalReads {A B : Type} {c : Code}
    (input : ∀ p rt, Inputs A (ClightCall p rt))
    (stop : ∀ p rt x call, (input p rt).Rep x call →
      (input p rt).Rep x { call with continuation := .stop })
    (out : MemRep B) (f : A → B)
    (nodup : (c.definitions.map Prod.fst).Nodup) (fields : c.placed = true)
    (closed : c.checked = true)
    (run : ∀ ⦃p rt⦄, c.In p → ∀ x call, (input p rt).Rep x call →
      ∃ v, Reads p rt call.memory c.function call.arguments v ∧ ∀ t, out.holds t (f x) v) :
    let p := program c
    let rt := chosenBase p MpzGhost.ofExtent
    TotalCorrect (clightMemorySystem p rt c.function)
      ((input p rt).atCalls (stop p rt)) (out.outputs p rt) f := by
  obtain ⟨within, checked, entry⟩ := placed nodup fields
  let rt := chosenBase (program c) MpzGhost.ofExtent
  refine Numbers.totalCalls
    (externalCallsClosed_of_callsClosedCheck within.nodup (functions := c.internal)
      (checked.trans closed))
    ((oneResult_chosenBase _ _).externalsFunctional _ _) entry
    (input (program c) rt) (stop _ _) out f ?_
  intro x call args
  obtain ⟨v, reads, rep⟩ := run (rt := rt) within x call args
  obtain ⟨last, _, _, returns⟩ := reads.run call.memory (.refl _)
  exact Numbers.Returns.of_call (rep last)
    fun caller result locals temps k => returns caller (some result) locals temps k

/-- A read-only call gives a terminating trace. The call check and uniqueness
of the runtime make the result independent of the trace. -/
theorem computes {A B : Type} {c : Code} (field : Slot) (encode : A → UInt64)
    (out : MemRep B) (f : A → B)
    (nodup : (c.definitions.map Prod.fst).Nodup) (fields : c.placed = true)
    (closed : c.checked = true)
    (run : ∀ ⦃p rt m vs⦄, c.In p → ∀ x, At field m vs (encode x) →
      ∃ v, Reads p rt m c.function vs v ∧ ∀ t, out.holds t (f x) v) :
    Computes c field encode out f := by
  apply totalReads (fun p rt => inputs p rt field encode) (fun _ _ _ _ h => h)
    out f nodup fields closed
  exact fun _ _ within x _ args => run within x args

/-- Source types with a stored element count. Strings store the character
count separately from the number of bytes of their UTF-8 encoding. -/
inductive View : Type → Type 1
  | objects (α : Type) : View (_root_.Array α)
  | bytes : View ByteArray
  | floats : View FloatArray
  | characters : View _root_.String

variable {A : Type}

/-- Count the elements in the logical contents, independently of the header. -/
noncomputable def View.count : View A → A → Nat
  | .objects _ => fun a => a.toList.length
  | .bytes => fun a => a.data.toList.length
  | .floats => fun a => a.data.toList.length
  | .characters => fun a => a.toList.length

/-- The location of the element count in this kind of object. -/
def View.slot : View A → Slot
  | .objects _ | .bytes | .floats => .size
  | .characters => .length

/-- Clight transcription of each boxed accessor. -/
def View.code : View A → Code
  | .objects _ => Array.size
  | .bytes => ScalarArray.size .byte .boxed
  | .floats => ScalarArray.size .float .boxed
  | .characters => String.length

/-- The result of each accessor agrees with the element count when it fits
the tagged representation used by `lean_box`. -/
def Boxed (c : Code) (view : View A) (f : A → Nat) : Prop :=
  Computes c view.slot
    (fun x : {x // view.count x < 2 ^ 63} => UInt64.ofNat (view.count x.val))
    MemRep.nat (fun x => f x.val)

/-- Read the field through the cast helper and box the returned word. All
three structures use the same call sequence. Only the names and offsets differ. -/
theorem boxed (view : View A) (f : A → Nat) (agree : ∀ x, f x = view.count x) :
    Boxed view.code view f := by
  refine computes _ _ _ _ ?_ ?_ ?_ ?_
  · cases view <;> simp only [View.code] <;> decide +kernel
  · cases view <;> simp only [View.code] <;> decide +kernel
  · cases view <;> simp only [View.code] <;> decide +kernel
  · rintro p rt m args within ⟨x, small⟩ ⟨b, rfl, live, load⟩
    let n := view.count x
    have nat : (UInt64.ofNat n).toNat = n :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_trans small (by decide))
    refine ⟨.long (taggedWord n), ?_, fun _ => ⟨?_, ?_⟩⟩
    · rw [← nat]
      cases view <;>
        exact ObjectBody.boxed_reads within.nodup
          (within.callee (.head _)) (within.callee (.tail _ (.tail _ (.head _))))
          (by decide +kernel) (by decide +kernel) rfl
          (Shape.word_reads _ within.nodup (within.callee (.tail _ (.head _)))
            (within.offsets _ (.head _)) (by rfl) live load)
    · rw [agree]; exact small
    · rw [agree]

/-- A boxed count for arrays with elements in `Type`. -/
theorem objects (α : Type) : Boxed Array.size (.objects α) _root_.Array.size :=
  boxed (.objects α) _root_.Array.size fun _ => rfl

/-- A boxed count for a byte array. -/
theorem bytes : Boxed (ScalarArray.size .byte .boxed) .bytes ByteArray.size :=
  boxed .bytes ByteArray.size fun _ => rfl

/-- A boxed count for a float array, including NaNs and negative zero. -/
theorem floats : Boxed (ScalarArray.size .float .boxed) .floats FloatArray.size :=
  boxed .floats FloatArray.size fun _ => rfl

/-- A character count, including multibyte characters. -/
theorem characters : Boxed String.length .characters _root_.String.length :=
  boxed .characters _root_.String.length fun _ => _root_.String.length_toList.symm

/-- Word-returning accessors share the scalar-array body. The string API
exposes a boxed character count only. -/
def View.word (view : View A) (h : view.slot = .size) : Code :=
  match view with
  | .objects _ => Array.usize
  | .bytes | .floats => ScalarArray.usize
  | .characters => nomatch h

/-- An element count returned as a machine word, for every count that fits the field. -/
def Unboxed (c : Code) (view : View A) (f : A → USize) : Prop :=
  Computes c .size
    (fun x : {x // view.count x < 2 ^ 64} => UInt64.ofNat (view.count x.val))
    (Word.output USize) (fun x => f x.val)

/-- The unboxed readers return the word directly. The width hypothesis
identifies this LP64 value with Lean's platform-dependent `USize`. -/
theorem unboxed (width : System.Platform.numBits = 64) (view : View A)
    (h : view.slot = .size) (f : A → USize)
    (agree : ∀ x, f x = (view.count x).toUSize) : Unboxed (view.word h) view f := by
  refine computes _ _ _ _ ?_ ?_ ?_ ?_
  · cases view <;> first | contradiction | simp only [View.word] <;> decide +kernel
  · cases view <;> first | contradiction | simp only [View.word] <;> decide +kernel
  · cases view <;> first | contradiction | simp only [View.word] <;> decide +kernel
  · rintro p rt m args within ⟨x, _⟩ ⟨b, rfl, live, load⟩
    refine ⟨.long (UInt64.ofNat (view.count x)), ?_, fun _ => ?_⟩
    · cases view <;> try contradiction
      all_goals
        exact Shape.word_reads _ within.nodup (within.callee (.head _))
          (within.offsets _ (.head _)) (by rfl) live load
    · change Value.long _ = Value.long (f x).toUInt64
      rw [agree]
      congr 1
      apply UInt64.toNat_inj.mp
      rw [USize.toNat_toUInt64, UInt64.toNat_ofNat', ← width]
      exact USize.toNat_ofNat'.symm

/-- Unboxed size of an array with elements in `Type`. -/
theorem objectsWord (α : Type) (width : System.Platform.numBits = 64) :
    Unboxed Array.usize (.objects α) _root_.Array.usize :=
  unboxed width (.objects α) rfl _root_.Array.usize fun _ => rfl

/-- Unboxed size of a byte array. -/
theorem bytesWord (width : System.Platform.numBits = 64) :
    Unboxed ScalarArray.usize .bytes ByteArray.usize :=
  unboxed width .bytes rfl ByteArray.usize fun _ => rfl

/-- Unboxed size of a float array. -/
theorem floatsWord (width : System.Platform.numBits = 64) :
    Unboxed ScalarArray.usize .floats FloatArray.usize :=
  unboxed width .floats rfl FloatArray.usize fun _ => rfl

/-- The size field of a string includes one NUL terminator. The UTF-8
accessor subtracts one before boxing the byte count. -/
def ByteCount (c : Code) (f : _root_.String → Nat) : Prop :=
  Computes c .size
    (fun x : {s : _root_.String // s.toByteArray.size < 2 ^ 63} =>
      UInt64.ofNat (x.val.toByteArray.size + 1))
    MemRep.nat (fun x => f x.val)

/-- The C result counts bytes of the string's encoding, even for strings
with embedded NULs. It only uses the stored size. -/
theorem byteCount : ByteCount String.byteSize _root_.String.utf8ByteSize := by
  refine computes _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rintro p rt m vs within ⟨s, small⟩ ⟨b, rfl, live, load⟩
  exact ⟨_, stringByteSize_from_word within.nodup (within.callee (.head _))
    (within.callee (.tail _ (.head _))) (within.callee (.tail _ (.tail _ (.head _))))
    (within.offsets _ (.head _)) live (Nat.lt_trans small (by decide)) load,
    fun _ => ⟨small, rfl⟩⟩

/-- Forget the elements, capacity and header bits of a pointer array.
The full array representation already supplies the size field. -/
theorem At.array {m : Memory.State} {a : _root_.Array A} {b : Block} {e : MemRep A}
    (valid : m.validBlock b)
    (rep : (arrayRep e).holds m a.toList (.pointer b .zero)) :
    At .size m [.pointer b .zero] (UInt64.ofNat ((View.objects A).count a)) := by
  obtain ⟨b', _, _, eq, fields, _⟩ := rep
  cases eq
  exact ⟨_, rfl, valid, fields.2.1⟩

/-- The byte and float array representations use the same size field,
irrespective of the width or contents of the elements. -/
theorem At.scalars {k : Source.Model.ScalarKind} {m : Memory.State}
    {xs : List k.Element} {b : Block} (valid : m.validBlock b)
    (rep : k.rep.holds m xs (.pointer b .zero)) :
    At .size m [.pointer b .zero] (UInt64.ofNat xs.length) := by
  obtain ⟨b', eq, _, load, _⟩ := rep
  cases eq
  exact ⟨_, rfl, valid, load⟩

/-- The same live string object supplies both observations. The byte count
includes the terminator in memory. The character count is exact. -/
theorem At.string {m : Memory.State} {s : _root_.String} {b : Block}
    (valid : m.validBlock b) (rep : stringObjectRep.holds m s (.pointer b .zero)) :
    At .size m [.pointer b .zero] (UInt64.ofNat (s.toByteArray.size + 1)) ∧
    At .length m [.pointer b .zero] (UInt64.ofNat (View.characters.count s)) := by
  refine ⟨⟨_, rfl, valid, (ObjectBody.size_load rep).1⟩, ?_⟩
  obtain ⟨b', eq, _, _, _, _, load, _⟩ := rep
  cases eq
  simpa only [View.count, _root_.String.length_toList] using
    (show At .length m [.pointer b .zero] (UInt64.ofNat s.length) from ⟨_, rfl, valid, load⟩)

end Length
end CertiLean.Tactic.Header.Inline
