/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NatToInt
public import CertiLean.EndToEnd.Closing.OfBitVec
public import CertiLean.Contract.Exact.Scalar
public import CertiLean.Contract.Rows.Inline.OfNat
public import CertiLean.EndToEnd.Evaluation.HeaderFunction

/-! # Narrowing a tagged number into a machine word

The operand is selected from the caller's parameters. The tagged branch
of each conversion reads the number and releases it if owned. The returned
bits determine the entire Lean result through an injective view. -/

@[expose] public section

namespace CertiLean.EmitC.NarrowCall

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline Tactic.Header.Inline.Numbers
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement DirectCall
open Contract.OfBitVec Contract.OfNat

/-- The C entry points differ in ownership and the signed casts. -/
inductive Operation where
  | owned
  | borrowed
  | signed
  | integer

/-- Actual Clight header for the conversion named by the emitted call. -/
def header (k : Source.ScalarKind) : Operation → Clight.Function
  | .owned => OfNatClight.clight1OfNatMkFunction (clightKind k)
      Contract.NatComparison.objectPointer (lp64Identifiers k).argument (lp64MkIdentifiers k)
  | .borrowed => OfNatClight.clight1OfNatFunction (clightKind k)
      Contract.NatComparison.objectPointer (lp64Identifiers k)
  | .signed => OfNatClight.clight1IntOfNatFunction (clightKind k)
      Contract.NatComparison.objectPointer (lp64Identifiers k)
  | .integer => OfNatClight.clight1IntOfNatFunction (clightKind k)
      Contract.NatComparison.objectPointer (lp64Identifiers k)
      (OfNatClight.ofIntInner (clightKind k)
        (LP64ClightContext.sourceIdentifier NatCompareClight.scalarToInt64Name))

/-- Exactly the program facts that the chosen header uses on tagged numbers. -/
def SliceFor (p : CheckedProgram) (k : Source.ScalarKind) : Operation → Prop
  | .owned => MkSlice p k (lp64Identifiers k) (lp64MkIdentifiers k) externalDec
  | .borrowed => Slice p (lp64Identifiers k)
  | .signed => IntSlice p (lp64Identifiers k)
  | .integer => OfIntSlice p (lp64Identifiers k)
      (LP64ClightContext.sourceIdentifier NatCompareClight.scalarToInt64Name)

/-- Add the slow path declaration when `lean.h` is its only source. -/
noncomputable def extend (i : Closing.Input) (file : i.whole = i.file)
    (k : Source.ScalarKind) (op : Operation) : Closing.Input :=
  match op with
  | .signed | .integer =>
    i.withHeaderFunction file (LP64ClightContext.sourceIdentifier (clightKind k).intBigSymbol)
      (RuntimeHeaderClight.externalFundef LP64ClightContext.context (Contract.BigWord.bigIntTo k).spec)
  | _ => i.withHeaderFunction file (LP64ClightContext.sourceIdentifier (clightKind k).bigSymbol)
    (RuntimeHeaderClight.externalFundef LP64ClightContext.context (Contract.Number.bigNat k).spec)

/-- A result represented by exactly the bits of an unsigned word. -/
def outputWord (k : Source.ScalarKind) : MemRep k.Word where
  holds _ w v := v = Header.scalarValue k w
  functional _ _ _ _ h h' := Contract.scalarValue_injective (h.symm.trans h')

/-- Check the wrapper and its actual target in the same program. -/
structure Checked (i : Closing.Input) (l : Layout) (s : Slots 1)
    (k : Source.ScalarKind) (op : Operation) (fs : List Clight.Ident) : Prop where
  shape : l.Matches (wordType k) i.function
  slots : s.Matches l
  defined : (l.callee, .function (.internal (header k op))) ∈ i.program.input.definitions
  abi : signature l.operands = [object]
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: fs) = true
  slice : SliceFor i.program k op

/-- Any unused arguments vary freely. The only operand is the tagged number. -/
noncomputable def inputs (i : Closing.Input) (s : Slots 1) (n : Nat) :=
  s.inputs i.program (chosenBase i.program MpzGhost.ofExtent)
    (fun _ vs => vs = [.long (taggedWord n)]) ⟨Memory.empty, [.long (taggedWord n)], rfl, rfl⟩

variable {i : Closing.Input} {l : Layout} {s : Slots 1} {k : Source.ScalarKind}
  {fs : List Clight.Ident} {op : Operation}

/-- An unsigned operand is its own payload. For signed integers the
input uses the tagged integer encoding and the output uses the low bits. -/
inductive Cast : Operation → Nat → Nat → Prop
  | owned {n} (h : n < 2 ^ 63) : Cast .owned n n
  | borrowed {n} (h : n < 2 ^ 63) : Cast .borrowed n n
  | signed {n} (h : n < 2 ^ 63) : Cast .signed n n
  | integer {x} (h : Source.Model.IntSmall x) :
      Cast .integer (Source.Model.intPayload x) (x % 2 ^ 64).toNat

/-- The run of the checked conversion produces the word of the source result
for all inputs that fit the tagged representation, including erased wrappers. -/
theorem total {B : Type} {a n : Nat} (ok : Checked i l s k op fs)
    (view : B → k.Word) (inj : Function.Injective view) (result : B)
    (castInput : Cast op a n) (bits : view result = k.ofNatWord n) :
    let rt := chosenBase i.program MpzGhost.ofExtent
    TotalCorrect (clightMemorySystem i.program rt i.function)
      ((inputs i s a).atCalls fun _ _ h => h)
      ((projected (outputWord k) view inj).outputs i.program rt)
      (fun _ => result) := by
  refine DirectCall.total ok.member ok.closed (inputs i s a) (fun _ _ h => h)
    (projected (outputWord k) view inj) result ?_
  rintro c ⟨vs, select, rfl⟩
  have abi : fundefType (.internal (header k op)) =
      .function (signature l.operands) (wordType k) Clight.defaultCallingConvention := by
    rw [ok.abi]; cases op <;> cases k <;> rfl
  obtain ⟨final, v, _, read, tr, steps⟩ := DirectCall.executes
    (m := c.memory) (rt := chosenBase i.program MpzGhost.ofExtent)
    (owned := fun _ => False) (out := fun _ v => v = Header.scalarValue k (view result))
    ok.shape (by cases k <;> constructor) i.programCertificate.definitionNamesNodup
    ok.defined abi (ok.slots.1.trans select.1) (Slots.passes ok.slots select _ _)
    (by intro v h; rw [List.mem_singleton.mp h]; exact fun _ => rfl)
    (fun _ h => h.elim) (by
      intro body _
      have data : DataRuntimeIncludes (chosenBase i.program MpzGhost.ofExtent)
          i.program Program.GeneratedMainInlineHeader.identifiers.projection :=
        (DataRuntimeIncludes.dataRuntime _ _ _).lift _
      have registry : ContractLayer.Includes (chosenBase i.program MpzGhost.ofExtent) MpzGhost.ofExtent :=
        (NatToInt.contracts i.program).mono fun _ h => Contract.mem_layerRegistry_of_mem_registry h
      have value : resultValue k n = Header.scalarValue k (k.ofNatWord n) := by
        cases k <;> rfl
      have cast : CastedValue (clightModel i.program (chosenBase i.program MpzGhost.ofExtent))
          (wordType k) (resultValue k n) := by
        rw [value]
        intro mem
        cases word_casted k (k.ofNatWord n) i.program (chosenBase i.program MpzGhost.ofExtent) mem with
        | cons h => exact h
      have slice := ok.slice
      cases castInput
      case' owned small =>
        obtain ⟨exit, kept, trace, run⟩ := mk_callReturn slice
          (returnsOnTagged_external data.refCount) data.isScalar registry small body
      case' borrowed small =>
        obtain ⟨exit, kept, trace, run⟩ := ofNat_callReturn slice data.isScalar registry k small body
      case' signed small =>
        obtain ⟨exit, kept, trace, run⟩ := intOfNat_callReturn slice data.isScalar registry k small body
      case' integer small =>
        obtain ⟨exit, kept, trace, run⟩ := ofInt_callReturn slice data.isScalar registry k small body
      all_goals exact ⟨exit, _, kept.outside _, cast, fun _ _ => value.trans (congrArg _ bits.symm),
        fun _ _ _ _ _ => ⟨trace, run _ _ _ _ _⟩⟩)
  exact ⟨v, final, tr, read, steps⟩

/-- If the source operand is already bounded, prove the word equation
from its natural interpretation. -/
theorem finite {B : Type} (ok : Checked i l s k .owned fs) (n : Nat)
    (view : B → k.Word) (inj : Function.Injective view) (result : B)
    (small : n < 2 ^ 63) (number : k.wordToNat (view result) = n) :
    let rt := chosenBase i.program MpzGhost.ofExtent
    TotalCorrect (clightMemorySystem i.program rt i.function)
      ((inputs i s n).atCalls fun _ _ h => h)
      ((projected (outputWord k) view inj).outputs i.program rt)
      (fun _ => result) :=
  total ok view inj result (.owned small) (Tactic.Header.Inline.OfNat.word_of_number
    (kind := k) (w := view result) number)

/-- An integer conversion reduces to the low bits at the chosen width. -/
theorem integer {B : Type} (ok : Checked i l s k .integer fs) (x : Int)
    (view : B → k.Word) (inj : Function.Injective view) (result : B)
    (small : Source.Model.IntSmall x)
    (number : k.wordToNat (view result) = (BitVec.ofInt (Tactic.Header.Inline.OfNat.width k) x).toNat) :
    let rt := chosenBase i.program MpzGhost.ofExtent
    TotalCorrect (clightMemorySystem i.program rt i.function)
      ((inputs i s (Source.Model.intPayload x)).atCalls fun _ _ h => h)
      ((projected (outputWord k) view inj).outputs i.program rt)
      (fun _ => result) :=
  total ok view inj result (.integer small) (Tactic.Header.Inline.OfNat.word_of_int
    (kind := k) (w := view result) number)

/-- Zero extension is injective on either supported platform width. -/
theorem sizeView {B : Type} (view : B → USize) (inj : Function.Injective view) :
    Function.Injective (fun b => (view b).toUInt64) :=
  fun _ _ h => inj (USize.toUInt64_inj.mp h)

end CertiLean.EmitC.NarrowCall
