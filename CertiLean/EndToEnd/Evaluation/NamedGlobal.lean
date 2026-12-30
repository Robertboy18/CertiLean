/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Closing.Pack.Assign
public import CertiLean.EndToEnd.Evaluation.GroundLoad

/-!
# Reading a named Lean value from a global

A getter can erase a wrapper around a different declaration without
evaluating that declaration. Check the binding in the program's function
table and the equation in Lean. The Clight proof works for *every* object
word in the slot. A separate proof about the producer can then supply
any functional representation of the named value.
-/

@[expose] public section
namespace CertiLean.EmitC.GroundLoad

open CompCert.V318 Concrete Concrete.Global Concrete.Runtime
open EndToEnd Source.Claim
open CertiLean.Tactic.Header.Inline.ObjectBody (object)

variable {i : Closing.Input} {key : String} {l : Layout} {A B : Type}

/-- Starting in the program's initial memory, the slot can receive any object word.
This constructs a caller independently of the getter's intended result. -/
theorem store (i : Closing.Input) (key : String)
    (writable : Closing.Pack.globalDefinedCheck i.evaluation.lowered.definitions
      (LP64ClightContext.sourceIdentifier key) = true)
    (w : Value) (word : Partial.Word w) : ∃ m, Stored i (LP64ClightContext.sourceIdentifier key) m w := by
  obtain ⟨initial, init⟩ := i.initialMemory_exists
  obtain ⟨b, address, access⟩ := Closing.Pack.writable_of_globalDefinedCheck init writable
  have valid := initialMemory_findSymbol_validBlock
    i.programCertificate.definitionNamesNodup init address
  obtain ⟨m, set⟩ := initial.store_exists_of_validAccess .int64 b 0 w access
  refine ⟨m, word, b, address, ?_, ?_⟩
  · unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_store set]
    exact valid
  · rw [Memory.State.load_store_same set, Memory.decode_encode_of_canonical (type := object) rfl word]

/-- Reading the word itself requires no interpretation of the object or its fields. -/
def exactWord : MemRep Value where
  holds _ x v := v = x
  functional _ _ _ _ hx hy := hx.symm.trans hy

/-- The getter returns exactly the word in the named global, for any contents.
When the global holds the named Lean value, the result also represents the
source wrapper. Initialization is a separate obligation on the producer. -/
def Reads (i : Closing.Input) (key : String) (target : Lean.Name) (value : B)
    (view : A → B) (result : A) : Prop :=
  (i.resolved.functions.lookup target).map
    (fun entry => (entry.declarationCName, entry.signature.params.size)) = some (key, 0) ∧
  view result = value ∧
  (∀ w, Partial.Word w → ∃ m, Stored i (LP64ClightContext.sourceIdentifier key) m w) ∧
  ∃ inj : Function.Injective view, ∀ m w, Stored i (LP64ClightContext.sourceIdentifier key) m w → ∀ rt,
    let sys := clightMemorySystem i.program rt i.function
    let calls := (inputs i rt m).atCalls fun _ _ h => h
    TotalCorrect sys calls (exactWord.outputs i.program rt) (fun _ => w) ∧
    ∀ rep : MemRep B, (∀ final, m.PreservesExistingBlocks final → rep.holds final value w) →
      TotalCorrect sys calls ((DirectCall.projected rep view inj).outputs i.program rt) (fun _ => result)

/-- Resolve the same name that the C body loads. Both conclusions use the
complete checked body, including the absence of calls and other writes. -/
theorem Checked.reads (ok : Checked i l key) (target : Lean.Name) (value : B)
    (view : A → B) (inj : Function.Injective view) (result : A)
    (binding : (i.resolved.functions.lookup target).map
      (fun entry => (entry.declarationCName, entry.signature.params.size)) = some (key, 0))
    (writable : Closing.Pack.globalDefinedCheck i.evaluation.lowered.definitions
      (LP64ClightContext.sourceIdentifier key) = true)
    (eq : view result = value) : Reads i key target value view result := by
  refine ⟨binding, eq, store i key writable, inj, ?_⟩
  rintro m w ⟨word, b, address, valid, read⟩ rt
  refine ⟨ok.total rt address valid read word (fun _ _ => rfl), ?_⟩
  intro rep held
  apply ok.total rt address valid read word
  intro final keeps
  change rep.holds final (view result) w
  rw [eq]
  exact held final keeps

end CertiLean.EmitC.GroundLoad
