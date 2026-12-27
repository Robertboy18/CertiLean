/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Claim.ObjectLength
public import CertiLean.Contract.Scalar.FloatPush
public import CertiLean.Source.Claim.ScalarPayload
import all Init.Data.ByteArray.Basic
import all Init.Data.FloatArray.Basic

/-!
# Indexed reads from scalar arrays

The same proof covers bytes and doubles at natural and machine-word
indices. It constructs a memory for each in-bounds source call by filling
a reserved buffer. The result for doubles preserves all the IEEE bits.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLean.Source.Claim CertiLean.EndToEnd
open CertiLean.Source.Model (ScalarKind ScalarIndex)
open CertiLean.Tactic.Header.NatArithRun
open CertiLean.Runtime.Header.Inline
open ObjectBody

namespace ScalarRead

open Contract.ScalarArray (Fits ArrayAt)

/-- Filling an exclusive buffer whose capacity already includes the end of
the list never requests growth. Each intermediate size fits the layout. -/
private theorem fits {k : ScalarKind} {c : Nat} (small : c < k.capacityLimit)
    {n m : Nat} (room : n + m ≤ c) : Fits k n c m := by
  induction m generalizing n with
  | zero => exact True.intro
  | succ m ih =>
    have space : n + 1 ≤ c := by omega
    rw [Fits, Source.Model.ScalarPush.capacity, ite_eq_left space]
    exact ⟨(ScalarKind.capacity_fits small).2, ih (by omega)⟩

/-- Realize every representable list in a live scalar array. The allocation
uses exactly the required capacity, and the stores are the verified
append operations for this element representation. -/
theorem realize {k : ScalarKind} (xs : List k.Element) (small : xs.length < k.capacityLimit) :
    ∃ m b, m.validBlock b ∧ k.rep.holds m xs (.pointer b .zero) := by
  obtain ⟨m, built⟩ := Contract.ScalarReserve.allocate k Memory.empty 0 xs.length
  have start := Contract.ScalarArray.reserved built small
  obtain ⟨final, v, appended⟩ := start.appends (ys := xs) (fits small (by simp))
  have held := appended.result start
  obtain ⟨b, _, rfl, valid, _⟩ := held.storage
  exact ⟨final, b, valid, by simpa only [List.nil_append] using held.data⟩

/-- The two calling conventions differ only in how the index is encoded. -/
def word (form : ScalarIndex) (i : Nat) : UInt64 :=
  match form with
  | .boxed => taggedWord i
  | .word => UInt64.ofNat i

/-- Both C entry points perform the same load. For the boxed index the
stored count also bounds the argument of the unboxing helper. -/
theorem reads {k : ScalarKind} (form : ScalarIndex) {p : CheckedProgram} {rt : Interface}
    {m : Memory.State} {b : Block} {xs : List k.Element} {i : Nat} {x : k.Element}
    (within : (ScalarArray.get k form).In p) (live : m.validBlock b)
    (held : k.rep.holds m xs (.pointer b Offset.zero))
    (small : xs.length < k.capacityLimit) (elem : xs[i]? = some x) :
    Reads p rt m (ScalarArray.get k form).function
      [.pointer b .zero, .long (word form i)] (k.value x) := by
  cases form with
  | word =>
    exact ScalarArray.uget_reads within.nodup (fun _ member => within.callee member)
      (within.offsets _ (.head _)) live held elem
  | boxed =>
    have bound := Nat.lt_trans (List.getElem?_eq_some_iff.mp elem).1
      (ScalarKind.capacity_fits small).1
    exact unboxed_updates within.nodup (within.callee (.head _))
      (within.callee (.tail _ (.head _))) (by cases k <;> decide +kernel) rfl bound
      (element_casts k x) (ScalarArray.uget_reads within.nodup
        (fun _ member => within.callee (.tail _ (.tail _ member)))
        (within.offsets _ (.head _)) live held elem)

/-- A byte is returned in the low bits of a zero-extended word. A double
is returned in the floating-point register with its original bits. -/
def result (k : ScalarKind) : MemRep k.Element where
  holds _ x v := k.value x = v
  functional _ _ _ _ h g := Contract.ScalarArray.value_injective (h.trans g.symm)

variable {A I B : Type} {k : ScalarKind}

/-- A source array with a layout that fits its machine representation,
and an index carrying the same bound as Lean's access operation. -/
structure Argument (items : A → List k.Element) (size : A → Nat) (index : I → Nat) where
  array : A
  pos : I
  small : (items array).length < k.capacityLimit
  inside : index pos < size array

/-- The source index's proof is erased before the call. Every caller with
the array representation and the right index word is included. -/
def inputs (form : ScalarIndex) (items : A → List k.Element) (size : A → Nat)
    (index : I → Nat) (p : CheckedProgram) (rt : Interface) :
    Inputs (Argument items size index) (ClightCall p rt) where
  Rep a call := ∃ b,
    call.arguments = [.pointer b .zero, .long (word form (index a.pos))] ∧
    call.memory.validBlock b ∧ k.rep.holds call.memory (items a.array) (.pointer b .zero)
  covers a := by
    obtain ⟨m, b, live, held⟩ := realize _ a.small
    exact ⟨⟨_, m, .stop⟩, b, rfl, live, held⟩

/-- The source result is compared to the returned C value by its exact
bit representation. This includes both signed zeros and every NaN payload. -/
def Gets (k : ScalarKind) (form : ScalarIndex) (c : Code) (items : A → List k.Element)
    (size : A → Nat) (index : I → Nat) (encode : B → k.Element)
    (get : ∀ a i, index i < size a → B) : Prop :=
  let p := Length.program c
  let rt := chosenBase p MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem p rt c.function)
    ((inputs form items size index p rt).atCalls fun _ _ h => h) ((result k).outputs p rt)
    (fun x => encode (get x.array x.pos x.inside))

/-- Once indexing the representation agrees with the source operation,
the verified row supplies termination and the unique answer for every
represented call. Both argument conventions use the same theorem. -/
theorem gets (k : ScalarKind) (form : ScalarIndex) (items : A → List k.Element)
    (size : A → Nat) (index : I → Nat) (encode : B → k.Element)
    (get : ∀ a i, index i < size a → B)
    (read : ∀ a i h, (items a)[index i]? = some (encode (get a i h))) :
    Gets k form (ScalarArray.get k form) items size index encode get := by
  refine Length.totalReads (c := ScalarArray.get k form) (inputs form items size index)
    (fun _ _ _ _ h => h) (result k) (fun x => encode (get x.array x.pos x.inside))
    (by cases k <;> cases form <;> decide +kernel)
    (by cases k <;> cases form <;> decide +kernel)
    (by cases k <;> cases form <;> decide +kernel) ?_
  rintro _ _ within a call ⟨b, args, live, held⟩
  refine ⟨_, ?_, fun _ => rfl⟩
  rw [args]
  exact reads form within live held a.small (read _ _ _)

/-- The indexed representation of a byte array is its list of bytes. -/
def bytes (a : ByteArray) : List ScalarKind.byte.Element := a.data.toList

/-- Extract the exact words stored consecutively in a float array. -/
def floats (a : FloatArray) : List ScalarKind.float.Element :=
  ScalarKind.float.elements (ScalarKind.payload a)

/-- At a tagged natural index the byte read is Lean's checked access. -/
theorem byteGet :
    Gets .byte .boxed (ScalarArray.get .byte .boxed) bytes ByteArray.size id id @ByteArray.get := by
  apply gets
  intro a i h
  change a.data.toList[i]? = some (a.get i h)
  rw [Array.getElem?_toList, Array.getElem?_eq_getElem (show i < a.data.size from h)]
  rfl

/-- The word-indexed access returns the same byte. -/
theorem byteUget :
    Gets .byte .word (ScalarArray.get .byte .word) bytes ByteArray.size USize.toNat id
      @ByteArray.uget :=
  gets _ _ _ _ _ _ _ ScalarKind.byte_uget

/-- The natural index selects the bits of the corresponding Lean double. -/
theorem floatGet :
    Gets .float .boxed (ScalarArray.get .float .boxed) floats FloatArray.size id Float.toBits
      @FloatArray.get :=
  gets _ _ _ _ _ _ _ ScalarKind.get_bits

/-- The machine index selects the same bits, with no floating-point arithmetic. -/
theorem floatUget :
    Gets .float .word (ScalarArray.get .float .word) floats FloatArray.size USize.toNat
      Float.toBits @FloatArray.uget :=
  gets _ _ _ _ _ _ _ ScalarKind.uget_bits

end ScalarRead
end CertiLean.Tactic.Header.Inline
