/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Claim.Header
public import CertiLean.Contract.Rows.Inline.OfNat
public import CertiLean.Contract.Exact.Scalar

/-!
# Conversions between unbounded numbers and machine words

Use the generated runtime with just the external contracts of the header.
In particular `UInt8.ofNat` can receive a heap natural, even though the
conversion with a proof of the bound, `UInt8.ofNatLT`, cannot.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLean.Source.Claim CertiLean.EndToEnd
open CertiLean.Runtime.Header.Inline
open Numbers

local notation "headerIds" => Program.GeneratedMainInlineHeader.identifiers.projection

namespace Code

/-- A header needs the generated data operations and the contracts of its own callees. -/
noncomputable def withContracts (c : Code) : Interface :=
  let data := GeneratedRuntime .empty c.standalone headerIds
  externalUnion data (ContractLayer.Chosen c.contracts MpzGhost.ofExtent data)

/-- The body and its dependencies are closed, with disjoint external names and
one selected outcome for each call of the runtime. -/
structure Closed (c : Code) : Prop where
  within : c.In c.standalone
  calls : c.checked = true
  distinct : (c.contracts.map Contract.Entry.external).Nodup
  whole : c.contracts.map Contract.Entry.parts = List.replicate c.contracts.length (· = .all)
  apart : ∀ f ∈ c.contracts.map Contract.Entry.external, f ∉ GeneratedRuntime.functions

variable {c : Code}

/-- The runtime cannot choose two different answers to a call. -/
theorem Closed.unique (h : c.Closed) :
    OneResult c.withContracts (GeneratedRuntime.functions ++ c.contracts.map Contract.Entry.external) :=
  ContractLayer.oneResult_chosen (GeneratedRuntime.oneResult _ _) h.distinct
    (fun _ member => .inl (List.eq_of_mem_replicate (h.whole ▸ List.mem_map_of_mem member))) h.apart

/-- The extent interpretation of big integers supplies the required contract
outcomes in every memory, including after an allocation. -/
theorem Closed.setting (h : c.Closed) (m : Memory.State) :
    Setting c c.standalone c.withContracts headerIds MpzGhost.ofExtent m :=
  ⟨h.within, extent.framed, (DataRuntimeIncludes.dataRuntime _ _ _).lift _,
    ContractLayer.includesOf_chosen _ _ _, fun later _ => Contract.ofExtent_satisfiable later⟩

/-- A single natural or signed argument, optionally indexed by a proof of its domain. -/
def Converts {A B C : Type} (c : Code) (e : Codec A) (read : B → A) (out : MemRep C)
    (f : B → C) : Prop :=
  TotalCorrect (clightMemorySystem c.standalone c.withContracts c.function)
    ((inputs c.standalone c.withContracts e extent fun b => [read b]).atCalls fun _ _ h => h)
    (out.outputs c.standalone c.withContracts) f

/-- Turn the call used by the refinement proof into total correctness for
every valid memory representation of the argument. -/
theorem Closed.converts {A B C : Type} {e : Codec A} {read : B → A} {out : MemRep C}
    {f : B → C} (h : c.Closed)
    (run : ∀ b x m, Setting c c.standalone c.withContracts headerIds MpzGhost.ofExtent m →
      (∀ t, m.PreservesExistingBlocks t → e.read MpzGhost.ofExtent t x = some (read b)) →
      Returned c.standalone c.withContracts c.function [x] m fun t v => out.holds t (f b) v) :
    c.Converts e read out f := by
  apply Numbers.total
    (externalCallsClosed_of_callsClosedCheck h.within.nodup (functions := c.internal) h.calls)
    (h.unique.externalsFunctional _ _) c.entry extent
  intro b xs m hs
  cases hs with
  | cons first rest =>
    cases rest
    obtain ⟨v, t, _, result, steps⟩ := run b _ m (h.setting m)
      fun _ keep => (first.preserved extent.framed keep).value
    exact Returns.of_call result steps

end Code

/-- The bits of a machine word determine its Lean value. -/
class Word.Faithful (A : Type) [Word A] : Prop where
  inj : ∀ {a b : A}, Word.word a = Word.word b → a = b

/-- A value of a signed or unsigned type is represented by its complete bit pattern. -/
def Word.output (A : Type) [Word A] [Word.Faithful A] : MemRep A where
  holds _ a v := v = Word.target a
  functional _ _ _ _ h k := Word.Faithful.inj (Contract.scalarValue_injective (h.symm.trans k))

instance : Word.Faithful UInt8 := ⟨fun h => h⟩
instance : Word.Faithful UInt16 := ⟨fun h => h⟩
instance : Word.Faithful UInt32 := ⟨fun h => h⟩
instance : Word.Faithful UInt64 := ⟨fun h => h⟩
instance : Word.Faithful Int8 := ⟨by rintro ⟨a⟩ ⟨b⟩ h; exact congrArg UInt8.toInt8 h⟩
instance : Word.Faithful Int16 := ⟨by rintro ⟨a⟩ ⟨b⟩ h; exact congrArg UInt16.toInt16 h⟩
instance : Word.Faithful Int32 := ⟨by rintro ⟨a⟩ ⟨b⟩ h; exact congrArg UInt32.toInt32 h⟩
instance : Word.Faithful Int64 := ⟨by rintro ⟨a⟩ ⟨b⟩ h; exact congrArg UInt64.toInt64 h⟩
instance : Word.Faithful Char := ⟨fun h => Char.ext h⟩
instance : Word.Faithful USize where
  inj {a b} h := USize.toNat_inj.mp
    (a.toNat_toUInt64.symm.trans ((congrArg UInt64.toNat h).trans b.toNat_toUInt64))

instance : Word.Faithful ISize where
  inj {a b} h := by
    cases a
    cases b
    exact congrArg USize.toISize (USize.toUInt64_inj.mp h)

namespace OfNat

/-- The signed and unsigned casts have one big-number helper each and
no reads of structure fields. -/
theorem closed (body : Body) (kind : Source.ScalarKind) : (code body kind).Closed where
  within := {
    nodup := (sound body kind).names
    defines := fun _ h => h
    offsets := by cases body <;> simp [code]
    sizes := by cases body <;> simp [code] }
  calls := by cases body <;> cases kind <;> decide +kernel
  distinct := by cases body <;> simp [code]
  whole := by cases body <;> rfl
  apart := by cases body <;> cases kind <;> decide +kernel

variable {A : Type} [Word A] [Word.Faithful A]

/-- One proof for both signed and unsigned destinations. Only the callee
that supplies the bits differs between those two cases. -/
theorem fromNat (signed : Bool) (f : Nat → A)
    (word : ∀ n, Word.word (f n) = (Word.kind A).ofNatWord n) :
    (code (if signed then .signedNat else .nat) (Word.kind A)).Converts
      nat id (Word.output A) f := by
  apply (closed _ _).converts
  intro n x m setting read
  show Returned _ _ _ _ _ fun _ v => v = Word.target (f n)
  rw [target_eq (word n)]
  cases signed
  · exact nat_returned setting read
  · exact signedNat_returned setting read

/-- A bound in the Lean signature is part of the input. The C side receives
only its number. This also covers a character's validity proof. -/
theorem bounded {P : Nat → Prop} (f : ∀ n, P n → A)
    (number : ∀ n h, (Word.kind A).wordToNat (Word.word (f n h)) = n) :
    ({ code .nat (Word.kind A) with dropped := [false, true] } : Code).Converts
      nat (Subtype.val (p := P)) (Word.output A)
      (fun n => f n.val n.property) := by
  apply (closed _ _).converts
  intro n x m setting read
  show Returned _ _ _ _ _ fun _ v => v = Word.target (f n.val n.property)
  rw [target_eq (word_of_number (number n.val n.property))]
  exact nat_returned setting read

/-- Both the tagged and the heap path return the two's complement residue
of the input, for every signed integer and every supported output width. -/
theorem fromInt (f : Int → A)
    (bits : ∀ i, (Word.kind A).wordToNat (Word.word (f i)) =
      (BitVec.ofInt (width (Word.kind A)) i).toNat) :
    (code .int (Word.kind A)).Converts int id (Word.output A) f := by
  apply (closed _ _).converts
  intro i x m setting read
  show Returned _ _ _ _ _ fun _ v => v = Word.target (f i)
  rw [target_eq (word_of_int (bits i))]
  exact int_returned setting read

end OfNat

end CertiLean.Tactic.Header.Inline
