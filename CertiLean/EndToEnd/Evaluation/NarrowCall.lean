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


/-- The tagged branch reads the payload directly. A consuming conversion
also releases the tagged input, which leaves the memory unchanged. -/
private theorem tagged {a n : Nat} (ok : Checked i l s k op fs)
    (castInput : Cast op a n) (body : Memory.State) :
    Returned i.program (chosenBase i.program MpzGhost.ofExtent) (header k op)
      [.long (taggedWord a)] body (fun _ v => v = resultValue k n) := by
  have data : DataRuntimeIncludes (chosenBase i.program MpzGhost.ofExtent)
      i.program Program.GeneratedMainInlineHeader.identifiers.projection :=
    (DataRuntimeIncludes.dataRuntime _ _ _).lift _
  have registry : ContractLayer.Includes (chosenBase i.program MpzGhost.ofExtent) MpzGhost.ofExtent :=
    (NatToInt.contracts i.program).mono fun _ h => Contract.mem_layerRegistry_of_mem_registry h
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
  all_goals exact ⟨_, exit, kept, rfl, fun _ _ _ _ _ => ⟨trace, run _ _ _ _ _⟩⟩

/-- A call of a narrowing helper determines the result of the entire
wrapper. Both paths give the same word and preserve the caller's frame. -/
private theorem returns {B : Type} {n : Nat} {rt : Runtime.Interface}
    (ok : Checked i l s k op fs) (view : B → k.Word) (inj : Function.Injective view)
    (result : B) (bits : view result = k.ofNatWord n)
    (c : ClightCall i.program rt) {v : Value} (select : s.Selects c.arguments [v])
    (casts : CastedValue (clightModel i.program rt) object v)
    (run : ∀ body, c.memory.PreservesExistingBlocks body →
      Returned i.program rt (header k op) [v] body (fun _ w => w = resultValue k n)) :
    Numbers.Returns i.program rt i.function c.arguments c.memory
      (projected (outputWord k) view inj) result := by
  have abi : fundefType (.internal (header k op)) =
      .function (signature l.operands) (wordType k) Clight.defaultCallingConvention := by
    rw [ok.abi]; cases op <;> cases k <;> rfl
  obtain ⟨final, v, _, read, tr, steps⟩ := DirectCall.executes
    (m := c.memory) (rt := rt)
    (owned := fun _ => False) (out := fun _ v => v = Header.scalarValue k (view result))
    ok.shape (by cases k <;> constructor) i.programCertificate.definitionNamesNodup
    ok.defined abi (ok.slots.1.trans select.1) (Slots.passes ok.slots select _ _)
    (fun _ h => List.mem_singleton.mp h ▸ casts)
    (fun _ h => h.elim) (by
      intro body enter
      obtain ⟨_, exit, kept, rfl, resume⟩ := run body enter
      have value : resultValue k n = Header.scalarValue k (k.ofNatWord n) := by
        cases k <;> rfl
      have cast : CastedValue (clightModel i.program rt)
          (wordType k) (resultValue k n) := by
        rw [value]
        intro mem
        cases word_casted k (k.ofNatWord n) i.program rt mem with
        | cons h => exact h
      exact ⟨exit, _, kept.outside _, cast, fun _ _ => value.trans (congrArg _ bits.symm), resume⟩)
  exact ⟨v, final, tr, read, steps⟩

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
  exact returns ok view inj result bits c select (fun _ => rfl) (fun body _ => tagged ok castInput body)

/-- Find the exact declaration of the helper for large integers. -/
def HasBig (p : CheckedProgram) (k : Source.ScalarKind) : Prop :=
  p.input.definitions.find? (fun x => x.1 == (OfNat.code.big k).1) = some (OfNat.code.big k)

/-- The selected runtime implements each signed helper, independently
of whether the caller's source parameter was a natural or an integer. -/
private theorem bigContract (p : CheckedProgram) (k : Source.ScalarKind) :
    ContractLayer.IncludesOf [Contract.BigWord.bigIntTo k]
      (chosenBase p MpzGhost.ofExtent) MpzGhost.ofExtent := by
  have route : ContractLayer.IncludesOf routeContracts
      (chosenBase p MpzGhost.ofExtent) MpzGhost.ofExtent :=
    routeContracts_of_runtimeContracts (ContractLayer.includesOf_chosen _ _ _)
  apply route.mono
  intro e h
  obtain rfl := List.mem_singleton.mp h
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_map_of_mem (show k ∈ Contract.OfNat.kinds by cases k <;> decide))))

/-- The mathematical argument supplying the bits of a signed result. -/
inductive SourceNumber : {A : Type} → Operation → Codec A → A → Nat → Prop where
  | natural (n : Nat) : SourceNumber .signed nat n n
  | integer (x : Int) : SourceNumber .integer int x (OfNat.residue x)

/-- Read a number in any admissible representation. A large natural is
also a large nonnegative signed integer, so both casts use the same
big-integer contract. A tagged number needs no contract for its value. -/
private theorem signedReturns {A : Type} {e : Codec A} {x : A} {n : Nat}
    {m : Memory.State} {v : Value} (ok : Checked i l s k op fs)
    (helper : HasBig i.program k) (source : SourceNumber op e x n)
    (read : Reads e MpzGhost.ofExtent m v x) :
    CastedValue (clightModel i.program (chosenBase i.program MpzGhost.ofExtent)) object v ∧
    Returned i.program (chosenBase i.program MpzGhost.ofExtent) (header k op)
      [v] m (fun _ w => w = resultValue k n) := by
  have scalar : IsScalarRuntimeLayer.Includes (chosenBase i.program MpzGhost.ofExtent) :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  have big : OfNat.code.big k ∈ i.program.input.definitions := List.mem_of_find?_eq_some helper
  have common := bigContract i.program k
  have slice := ok.slice
  cases source with
  | natural n =>
    rcases OfNat.nat_shape (show MpzGhost.ofExtent.natOf m v = some n from read.value) with
      ⟨small, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨fun _ => rfl, tagged ok (.signed small) _⟩
    refine ⟨fun _ => rfl, ?_⟩
    rw [← OfNat.resultValue_residue]
    refine OfNat.signed_mpz_returned (inner := OfNatClight.unboxInner (lp64Identifiers k))
      (i := n) slice.namesNodup scalar slice.isScalarMember big common ?_
    intro later kept
    obtain ⟨large, payload⟩ := NatArithRun.mpzOf_of_natOf
      (show MpzGhost.ofExtent.natOf later (.pointer b .zero) = some n from
        (read.preserved extent.framed kept).value)
    have bound : Source.Model.bound = 2 ^ 63 := rfl
    have above : ¬ Source.Model.IntSmall (n : Int) := by unfold Source.Model.IntSmall; omega
    simp [MpzGhost.intOf, payload, above]
  | integer x =>
    rcases OfNat.int_shape (show MpzGhost.ofExtent.intOf m v = some x from read.value) with
      ⟨small, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨fun _ => rfl, tagged ok (.integer small) _⟩
    exact ⟨fun _ => rfl, OfNat.signed_mpz_returned
      (inner := OfNatClight.ofIntInner (clightKind k)
        (LP64ClightContext.sourceIdentifier NatCompareClight.scalarToInt64Name))
      (i := x) slice.namesNodup scalar slice.isScalarMember big common
      (fun _ h => (read.preserved extent.framed h).value)⟩

/-- Narrow arbitrary signed or unsigned numbers into signed words. The
runtime can borrow any live MPZ object, and the size is unrestricted. -/
theorem signed {A B : Type} {e : Codec A} {x : A} {n : Nat} (ok : Checked i l s k op fs)
    (helper : HasBig i.program k) (source : SourceNumber op e x n)
    (view : B → k.Word) (inj : Function.Injective view) (result : B)
    (bits : view result = k.ofNatWord n) :
    let rt := chosenBase i.program MpzGhost.ofExtent
    TotalCorrect (clightMemorySystem i.program rt i.function)
      ((Arithmetic.arguments i.program e [x] s).atCalls fun _ _ h => h)
      ((projected (outputWord k) view inj).outputs i.program rt)
      (fun _ => result) := by
  refine DirectCall.total ok.member ok.closed (Arithmetic.arguments i.program e [x] s)
    (fun _ _ h => h) (projected (outputWord k) view inj) result ?_
  rintro c ⟨vs, select, args⟩
  cases args with
  | cons read rest =>
    cases rest
    exact returns ok view inj result bits c select (signedReturns ok helper source read).1
      fun _ h => (signedReturns ok helper source (read.preserved extent.framed h)).2

/-- The number table only uses the two wide variants for bounded inputs.
An unrestricted conversion to a smaller word needs its own helper too. -/
def entries (k : Source.ScalarKind) : List Contract.Entry :=
  Contract.Number.bigNat k :: Contract.registry

/-- Select an outcome for each of these calls at the same MPZ model. -/
noncomputable def unsignedRuntime (p : CheckedProgram) (k : Source.ScalarKind) :=
  let base := GeneratedRuntime .empty p Program.GeneratedMainInlineHeader.identifiers.projection
  externalUnion base (ContractLayer.Chosen (entries k) MpzGhost.ofExtent base)

/-- All helpers in the selected runtime have distinct names and a
single part. Thus the result is independent of the execution. -/
private theorem deterministic (p : CheckedProgram) (k : Source.ScalarKind) :
    OneResult (unsignedRuntime p k)
      (GeneratedRuntime.functions ++ (entries k).map Contract.Entry.external) := by
  apply ContractLayer.oneResult_chosen
    (GeneratedRuntime.oneResult p Program.GeneratedMainInlineHeader.identifiers.projection)
  · cases k <;> decide +kernel
  · intro e member
    have same : (entries k).map Contract.Entry.parts =
        List.replicate (entries k).length (· = .all) := rfl
    exact .inl (List.eq_of_mem_replicate (same ▸ List.mem_map_of_mem member))
  · cases k <;> decide +kernel

/-- Check that the actual declaration matches the registered ABI. -/
def HasUnsigned (p : CheckedProgram) (k : Source.ScalarKind) : Prop :=
  let id := (lp64Identifiers k).big
  let u := (lp64Identifiers k).unbox
  (p.input.definitions.find? (fun x => x.1 == u) = some (u, Inline.unbox.2) ∨
    p.input.definitions.find? (fun x => x.1 == u) = some (u, NatArithRun.unboxDefinition false)) ∧
  p.input.definitions.find? (fun x => x.1 == id) =
    some (id, .function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
      (Contract.Number.bigNat k).spec))

/-- An unsigned conversion at any width borrows its argument. Its
scalar path uses an inline or a registered external unbox operation. -/
private theorem unsignedReturns {m : Memory.State} {v : Value} {n : Nat}
    (ok : Checked i l s k .borrowed fs) (helper : HasUnsigned i.program k)
    (read : Reads nat MpzGhost.ofExtent m v n) :
    Returned i.program (unsignedRuntime i.program k) (header k .borrowed)
      [v] m (fun _ w => w = resultValue k n) := by
  have slice : Slice i.program (lp64Identifiers k) := ok.slice
  have scalar : IsScalarRuntimeLayer.Includes (unsignedRuntime i.program k) :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  have contracts : ContractLayer.IncludesOf (entries k) (unsignedRuntime i.program k)
      MpzGhost.ofExtent := ContractLayer.includesOf_chosen _ _ _
  refine OfNat.nat_returned_of (ghost := MpzGhost.ofExtent) slice.namesNodup scalar
    slice.isScalarMember slice.isScalar_not_mem ?_ slice.unbox_not_mem ?_
    (fun _ h => (read.preserved extent.framed h).value)
  · exact helper.1.imp List.mem_of_find?_eq_some fun member =>
      ⟨List.mem_of_find?_eq_some member, contracts.mono fun _ h => List.mem_cons_of_mem _ h⟩
  · intro _
    exact ⟨List.mem_of_find?_eq_some helper.2, by cases k <;> decide +kernel,
      contracts.mono fun _ h => by cases List.mem_singleton.mp h; exact List.mem_cons_self⟩

/-- The selected natural operand can be arbitrarily large. -/
noncomputable def unsignedInputs (p : CheckedProgram) (k : Source.ScalarKind)
    (s : Slots 1) (n : Nat) :=
  s.inputs p (unsignedRuntime p k)
    (fun m vs => ∃ v, vs = [v] ∧ Reads nat MpzGhost.ofExtent m v n) (by
      obtain ⟨m, v, _, live, value⟩ := nat.build (extent.ready Memory.empty) n
      exact ⟨m, [v], rfl, v, rfl, value, live⟩)

/-- The unsigned result is the source result at every natural input,
whether carried by a tagged word or by a live heap object. -/
theorem unsigned {B : Type} (ok : Checked i l s k .borrowed fs)
    (helper : HasUnsigned i.program k) (n : Nat) (view : B → k.Word)
    (inj : Function.Injective view) (result : B)
    (bits : view result = k.ofNatWord n) :
    let rt := unsignedRuntime i.program k
    TotalCorrect (clightMemorySystem i.program rt i.function)
      ((unsignedInputs i.program k s n).atCalls fun _ _ h => h)
      ((projected (outputWord k) view inj).outputs i.program rt)
      (fun _ => result) := by
  refine DirectCall.totalWith ok.member ok.closed ((deterministic _ k).externalsFunctional _ _)
    (unsignedInputs i.program k s n) (fun _ _ h => h) (projected (outputWord k) view inj) result ?_
  rintro c ⟨_, select, v, rfl, read⟩
  exact returns ok view inj result bits c select
    (NatArithBig.castedValue_of_natOf Program.GeneratedMainInlineHeader.identifiers read.value)
    fun _ h => unsignedReturns ok helper (read.preserved extent.framed h)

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
