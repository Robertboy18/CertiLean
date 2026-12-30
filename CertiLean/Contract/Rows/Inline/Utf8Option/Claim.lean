/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.Utf8Option.Run
public import CertiLean.Contract.Rows.Inline.Utf8Option.Run

/-!
# Optional raw string lookup with a fresh result cell

The domain includes every tagged byte index and every MPZ index at
or beyond the end of the string. In particular this includes every
represented index when the UTF-8 byte size is at most `2^63`. A
failure leaves the source heap unchanged, and a success allocates
one constructor holding the character as a tagged object field.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Option

open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.Tactic.Certify
open CertiLean.Source.Model (NatRep bound)

def strings : Tie := fun _ _ => StringCall.StringTie

def finish (s : CertiLean.Runtime.State) :
    Option Char → CertiLean.Runtime.State × CertiLean.Runtime.Value
  | none => (s, .tagged 0)
  | some c => s.allocate (cell c)

def step : Step := fun args s t result => ∃ text : _root_.String, ∃ v n i,
  args = [v, i] ∧ Represents.Is s text v ∧ NatRep s n i ∧
    (bound ≤ n → text.utf8ByteSize ≤ n) ∧
    (t, result) = finish s (String.Pos.Raw.get? text ⟨n⟩)

theorem within : step.Within (.calls String.Pos.Raw.get?) := by
  rintro _ s t result _ ⟨text, v, n, i, rfl, rep, idx, _, eq⟩
  refine ⟨text, _, _, rfl, rep, ⟨n⟩, _, [], rfl, Or.inr idx, rfl, ?_⟩
  cases h : String.Pos.Raw.get? text ⟨n⟩ with
  | none =>
    rw [h] at eq
    cases eq
    rfl
  | some c =>
    rw [h] at eq
    cases eq
    exact ⟨s.next, cell c, rfl, CertiLean.Runtime.State.allocate_lookup s (cell c), rfl, rfl⟩

theorem covered : Covers step strings code := by
  refine Sample.covers (by decide +kernel) (by decide +kernel)
    ((Sample.tied.1.2 trivial).1)
    ⟨[.heap 3, .tagged 0], _, _,
      ⟨"a", _, 0, _, rfl, ⟨3, _, rfl, rfl, _, _, _, rfl⟩, .small (by decide),
        fun h => absurd h (by decide), rfl⟩, by passes⟩

theorem index_of {s : CertiLean.Runtime.State} {w : BlockAllocation} {text : _root_.String}
    {n : Nat} {i : CertiLean.Runtime.Value} {u : Value} (idx : NatRep s n i)
    (large : bound ≤ n → text.utf8ByteSize ≤ n) (rep : w.ValueRelation i u) :
    Index text n u := by
  rcases idx with ⟨small, rfl⟩ | ⟨big, a, _, rfl, _, _⟩
  · obtain ⟨_, rfl⟩ := rep.bound_of_tagged
    exact .immediate small
  · obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp rep
    exact .heap _ (large big)

/-- Both branches implement the optional lookup, including the exact fresh constructor on success. -/
@[inline_row _root_.String.Pos.Raw.get?]
theorem get_refines : Refines (.of (.calls String.Pos.Raw.get?) step within) strings code := by
  refine ⟨?_, fun _ => nofun, covered⟩
  intro p defs ids rt ghost entry route data contracts args s t result taken
  obtain ⟨text, _, n, i, rfl, ⟨a, o, rfl, found, _, _, _, payload⟩, idx, large, eq⟩ := taken
  intro reserved w m vs caller locals temps cont ret relation held validBlocks related _
  change w.ArgumentsRelation [.heap a, i] vs at related
  cases related with | cons head rest =>
  cases rest with | cons index last =>
  cases last
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
  obtain ⟨other, same, holds⟩ := held a o _ _ _ _ found payload
  cases CertiLean.Runtime.stringRuntimeBytes_inj.mp same
  obtain ⟨u, final, kept, post, run⟩ := returned defs data (relation.heapBlockValid found)
    (ObjectReading.object holds) (index_of idx large index)
  obtain ⟨traces, steps⟩ := run caller ret locals temps cont
  cases h : String.Pos.Raw.get? text ⟨n⟩ with
  | none =>
    rw [h] at eq post
    cases eq
    obtain ⟨later, ext, _, rel⟩ := relation.preserveTarget kept
    refine ⟨_, _, later, traces, steps, ext, kept.preservesReservedBlocks validBlocks, rel,
      StringCall.StringTie.preserveTarget relation held kept ext, ?_, trivial⟩
    change u = .long 1 at post
    subst u
    exact ⟨.tagged 0 (by decide), trivial⟩
  | some c =>
    rw [h] at eq post
    cases eq
    obtain ⟨b, rfl, fresh, below, cellRep⟩ := post
    obtain ⟨later, ext, _, _, rel, pointer⟩ :=
      relation.allocateFreshOfBlock kept (Nat.le_of_not_lt fresh) below
        (fun e => fresh (validBlocks _ e)) (cell c) (valid c) (by
          intro world _ _ _ fields words bytes shape
          cases shape
          exact cellRep world)
    exact ⟨_, _, later, traces, steps, ext, kept.preservesReservedBlocks validBlocks, rel,
      StringCall.StringTie.allocate held relation kept ext (fun _ _ _ _ e => by cases e),
      pointer, trivial⟩

set_option linter.deprecated false in
/-- The legacy spelling calls the same entry with the same representation. -/
@[inline_row _root_.String.get?]
theorem old_get_refines : Refines (.of (.calls String.get?) step within) strings code :=
  get_refines

end CertiLean.Tactic.Header.Inline.Utf8Option
