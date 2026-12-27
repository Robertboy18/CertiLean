/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Comparison

/-!
# Comparisons of borrowed strings

The represented inputs are full LP64 string objects, including the UTF-8
bytes and terminator. The objects may share a block. The two runtime
contracts read their strings independently of the caller's frame.
-/

@[expose] public section

namespace CertiLean.EmitC.TextTest

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open EndToEnd Source.Claim RuntimeRefinement Contract
open Tactic.Header.Inline.ObjectBody (object)
open BinaryTest (Layout answer)

/-- The bound required by the LP64 object representation. -/
def Fits (s : String) : Prop := stringDataOffset + (s.utf8ByteSize + 1) < UInt64.size

/-- Borrowing a string requires a live block, with no ownership restriction. -/
def Holds (m : Memory.State) (s : String) (b : Block) : Prop :=
  m.validBlock b ∧ stringObjectRep.holds m s (.pointer b .zero)

/-- Local allocations and allocations of other strings preserve the text. -/
theorem Holds.preserved {m t : Memory.State} {s b} (h : Holds m s b)
    (ext : m.PreservesExistingBlocks t) : Holds t s b :=
  ⟨ext.validBlock h.1, @Tactic.Header.StringSize.stringRep_holds_preserved
    ObjectReading.constant _ _ ext _ h.1 _ h.2⟩

/-- Allocate a string from a literal while keeping every earlier object.
The same construction can therefore be used for both operands. -/
theorem allocate (m : Memory.State) (s : String) (fits : Fits s) :
    ∃ t b, m.PreservesExistingBlocks t ∧ Holds t s b := by
  let bytes := Global.generatedStringBytes s
  obtain ⟨literal, put⟩ := Memory.State.storeBytes_exists_of_rangePermission
    (m.allocate 0 bytes.length).1 m.nextBlock 0 (Memory.injectBytes bytes)
    (by simpa [Memory.injectBytes] using m.allocate_rangePermission 0 bytes.length .writable)
  have arg : LiteralStringArgumentMemory literal (.pointer m.nextBlock .zero) s := by
    refine ⟨_, rfl, ?_, ?_⟩
    · unfold Memory.State.validBlock
      rw [Memory.State.nextBlock_storeBytes put]
      exact m.allocate_validBlock_new 0 bytes.length
    · unfold Global.GeneratedStringReadback Global.BytesReadback
      simpa [Memory.injectBytes, bytes, Int.ofNat_eq_natCast] using
        Memory.State.loadBytes_storeBytes_same put
  obtain ⟨_, t, _, alloc, fresh⟩ := stringAllocationMemory_fresh arg fits
  have kept := ((Memory.State.PreservesExistingBlocks.refl m).allocate 0 bytes.length).storeBytes
    (by simp [Memory.State.validBlock]) put
  exact ⟨t, literal.nextBlock, kept.trans (stringAllocationMemory_preservesExistingBlocks alloc),
    (stringAllocationMemory_objectAllocationMemory alloc).freshBlockValid,
    stringRep_object fresh.1⟩

/-- All calls on the two texts, including aliases and arbitrary earlier
parameters. The size hypotheses suffice to construct at least one call. -/
def inputs (p : CheckedProgram) (rt : Interface) (l : Layout) (a b : String)
    (ha : Fits a) (hb : Fits b) : Inputs Unit (ClightCall p rt) where
  Rep _ c := ∃ front x y, c.arguments = front ++ [.pointer x .zero, .pointer y .zero] ∧
    l.ignored.length = front.length ∧ Holds c.memory a x ∧ Holds c.memory b y
  covers _ := by
    obtain ⟨m, x, _, left⟩ := allocate Memory.empty a ha
    obtain ⟨t, y, kept, right⟩ := allocate m b hb
    let front := List.replicate l.ignored.length (Value.long 1)
    exact ⟨⟨front ++ [.pointer x .zero, .pointer y .zero], t, .stop⟩, front, x, y, rfl,
      (List.length_replicate ..).symm, left.preserved kept, right⟩

/-- The two predicates with a byte result and two borrowed string parameters. -/
inductive Kind
  | eq | lt

/-- The runtime declaration chosen by the lowered call. -/
def Kind.entry : Kind → Entry
  | .eq => stringDecEqEntry
  | .lt => StringTests.entry .lt

/-- The Lean Boolean answer tested by the chosen contract. -/
def Kind.test : Kind → String → String → Bool
  | .eq => fun a b => decide (a = b)
  | .lt => fun a b => decide (a < b)

/-- The selected runtime satisfies every array-table entry, including
the borrowed string equality and measure operations. -/
theorem arrayContract (p : CheckedProgram) {e : Entry}
    (mem : e ∈ Tactic.Certify.ArrayCall.arrayEntries) :
    ContractLayer.IncludesOf [e] (chosenBase p MpzGhost.ofExtent) MpzGhost.ofExtent := by
  have all : ContractLayer.IncludesOf runtimeContracts (chosenBase p MpzGhost.ofExtent)
      MpzGhost.ofExtent := ContractLayer.includesOf_chosen _ _ _
  apply (routeContracts_of_runtimeContracts all).mono
  intro c h
  obtain rfl := List.mem_singleton.mp h
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem))

/-- The array table includes string equality. The table of borrowed
string tests supplies strict order at the same runtime. -/
theorem contracts (p : CheckedProgram) (k : Kind) :
    ContractLayer.IncludesOf [k.entry] (chosenBase p MpzGhost.ofExtent) MpzGhost.ofExtent := by
  cases k with
  | eq => exact arrayContract p (by simp [Kind.entry, Tactic.Certify.ArrayCall.arrayEntries])
  | lt =>
    have all : ContractLayer.IncludesOf runtimeContracts (chosenBase p MpzGhost.ofExtent)
        MpzGhost.ofExtent := ContractLayer.includesOf_chosen _ _ _
    apply all.mono
    intro e h
    obtain rfl := List.mem_singleton.mp h
    apply List.mem_append_left _ (mem_tableContracts (List.mem_append_left _ ?_))
    simp only [routeTableEntries, List.mem_append, List.mem_flatMap]
    exact .inr (.inr (.inr (.inr (.inr (.inr
      ⟨.fixed .stringTests, Source.Model.CallFamily.mem_kinds _,
        List.mem_map_of_mem (Source.Model.StringTestOp.mem_all .lt)⟩)))))

/-- Execute a comparison under its exact contract. Its result is independent
of the allocations and counts of the two strings. -/
theorem call {p : CheckedProgram} {m : Memory.State} {a b x y} (k : Kind)
    (left : Holds m a x) (right : Holds m b y) :
    DirectCall.Resume p (chosenBase p MpzGhost.ofExtent) k.entry.fundef
      [.pointer x .zero, .pointer y .zero] m m (.int (k.test a b).toUInt8.toUInt32) := by
  have available := contracts p k
  cases k with
  | eq =>
    unfold Kind.entry at available
    have word : Value.int (decide (a = b)).toUInt8.toUInt32 =
        .int (if a = b then 1 else 0) := by by_cases h : a = b <;> simp [h] <;> rfl
    exact DirectCall.external (available.exact (entry := stringDecEqEntry) (List.mem_singleton_self _)
      ⟨_, _, a, b, rfl, left.2, right.2, word, rfl⟩)
  | lt =>
    unfold Kind.entry at available
    have word : Value.int (decide (a < b)).toUInt8.toUInt32 =
        Scalar.valueOfBool (decide (a < b)) := by cases decide (a < b) <;> rfl
    exact DirectCall.external (available.exact (entry := StringTests.entry .lt) (List.mem_singleton_self _)
      ⟨_, _, a, b, rfl, left.2, right.2, word, rfl⟩)

/-- The compiled comparison computes the source answer on every pair
of texts whose objects fit in the LP64 memory model. -/
def Computes (i : Closing.Input) (l : Layout) (a b : String) (result : Bool) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  ∀ ha hb, TotalCorrect (clightMemorySystem i.program rt i.function)
    ((inputs i.program rt l a b ha hb).atCalls fun _ _ h => h)
    (answer.outputs i.program rt) (fun _ => result)

/-- Check the wrapper, external declaration and entry function, then apply
the comparison rule to the original source equation. -/
theorem total (i : Closing.Input) (l : Layout) (k : Kind)
    (shape : l.Matches i.function)
    (defined : lookupKey l.dec.toNat i.program.input.definitions =
      some (.function k.entry.fundef))
    (member : EntryCheck.memberCheck i = true)
    (closed : callsClosedCheckKey i.program [i.identifier] = true)
    (a b : String) (result : Bool) (eqn : k.test a b = result) :
    Computes i l a b result := by
  subst result
  intro ha hb
  let rt := chosenBase i.program MpzGhost.ofExtent
  refine DirectCall.total member closed (inputs i.program rt l a b ha hb)
    (fun _ _ h => h) answer _ ?_
  rintro c ⟨front, x, y, args, len, left, right⟩
  obtain ⟨final, _, tr, run⟩ := BinaryTest.compare (rt := rt) (m := c.memory)
    (x := .pointer x .zero) (y := .pointer y .zero) (result := k.test a b)
    shape i.programCertificate.definitionNamesNodup
    (mem_of_lookup (lookup_of_lookupKey defined)) (by cases k <;> rfl)
    (fun _ => rfl) (fun _ => rfl) front len
    (fun body ext => ⟨body, .refl _, call k (left.preserved ext) (right.preserved ext)⟩)
  rw [← args] at run
  exact ⟨_, final, tr, rfl, run⟩

end CertiLean.EmitC.TextTest
