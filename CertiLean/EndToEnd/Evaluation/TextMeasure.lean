/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.TextTest
public import CertiLean.EndToEnd.Evaluation.CallArguments

/-!
# A UTF-8 byte count or character count

The input is a complete live string. A count that fits in the tagged
natural representation may also determine an indexed Lean result.
-/

@[expose] public section

namespace CertiLean.EmitC.TextMeasure

open CompCert.V318 Concrete Concrete.Runtime
open EndToEnd Source.Claim RuntimeRefinement Contract DirectCall

/-- The two borrowed string measurements supported by the runtime. -/
inductive Kind
  | bytes | characters

/-- Measure on the source string, independent of its memory layout. -/
def Kind.read : Kind → String → Nat
  | .bytes => String.utf8ByteSize
  | .characters => String.length

/-- Runtime declaration of the selected measurement. -/
def Kind.entry : Kind → Entry
  | .bytes => stringUtf8ByteSizeEntry
  | .characters => stringLengthEntry

/-- Every selected string can be passed to the wrapper. Its other arguments
can be filled independently, including erased proofs and indices. -/
def arguments (p : CheckedProgram) (rt : Interface) (s : Slots 1) (x : String)
    (fits : TextTest.Fits x) : Inputs Unit (ClightCall p rt) :=
  s.inputs p rt (fun m vs => ∃ b, vs = [.pointer b .zero] ∧ TextTest.Holds m x b) (by
    obtain ⟨m, b, _, holds⟩ := TextTest.allocate Memory.empty x fits
    exact ⟨m, _, rfl, b, rfl, holds⟩)

/-- Apply the exact measure contract in the chosen runtime. The operation
leaves the memory unchanged, including all local blocks of the caller. -/
theorem call {p : CheckedProgram} {m : Memory.State} {x b} (k : Kind)
    (holds : TextTest.Holds m x b) (small : k.read x < Source.Model.bound) :
    Resume p (chosenBase p MpzGhost.ofExtent) k.entry.fundef
      [.pointer b .zero] m m (.long (taggedWord (k.read x))) := by
  have available := TextTest.arrayContract p (e := k.entry)
    (by cases k <;> simp [Kind.entry, Tactic.Certify.ArrayCall.arrayEntries])
  haveI : k.entry.Exact := by cases k <;> unfold Kind.entry <;> infer_instance
  refine DirectCall.external (available.exact (entry := k.entry) (List.mem_singleton_self _) ?_)
  cases k <;> exact ⟨_, x, rfl, holds.2, small, rfl, rfl⟩

/-- The count must fit the tagged result of the runtime contract and
the complete string must fit the LP64 object representation. -/
def Computes {B : Type} (i : Closing.Input) (s : Slots 1) (k : Kind) (x : String)
    (view : B → Nat) (inj : Function.Injective view) (result : B) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  ∀ fits, k.read x < Source.Model.bound →
    TotalCorrect (clightMemorySystem i.program rt i.function)
      ((arguments i.program rt s x fits).atCalls (fun _ _ h => h))
      ((projected MemRep.nat view inj).outputs i.program rt) (fun _ => result)

/-- The returned scalar determines the entire source result, including
any proof fields attached to a position. -/
theorem total {i : Closing.Input} {l : Layout} {s : Slots 1} {B : Type} (k : Kind)
    (ok : Checked i l s k.entry.fundef []) (x : String)
    (view : B → Nat) (inj : Function.Injective view) (result : B)
    (eqn : view result = k.read x) : Computes i s k x view inj result := by
  intro fits small
  refine DirectCall.total ok.member ok.closed (arguments i.program _ s x fits)
    (fun _ _ h => h) (projected MemRep.nat view inj) result ?_
  rintro c ⟨_, select, b, rfl, holds⟩
  refine ok.returns (projected MemRep.nat view inj) result select ?_ ?_
  · intro v h
    rw [List.mem_singleton.mp h]
    exact fun _ => rfl
  · intro body enter
    exact ⟨body, _, (.refl _ _), fun _ => rfl, fun final _ => by
      change MemRep.nat.holds final (view result) _
      rw [eqn]
      exact ⟨small, rfl⟩, call k (holds.preserved enter) small⟩

end CertiLean.EmitC.TextMeasure
