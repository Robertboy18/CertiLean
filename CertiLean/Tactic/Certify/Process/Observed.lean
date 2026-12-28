/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Publish
public import CertiLean.EndToEnd.Closing.Route.Inspect
public import CertiLean.EndToEnd.Closing.Closure.ClosedTerms

/-! # Checking the last task publication during source replay -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.FixedTask

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model.FixedTask

/-- A returned task needs a physical block just before marking. At this
point the counted invariant provides it for every nonpersistent task. -/
def inspect : CellReplay.Inspect
  | .heap a, heap =>
    match heap a with
    | some ⟨⟨.uncounted, _, _⟩, .task (.finished _)⟩ => false
    | _ => true
  | _, _ => true

/-- Zero counts on the child allow reading the result without another
claim about sharing, mutation or future worker actions. -/
def fixed (s : CertiLean.Runtime.State) : SourceValue → Bool
  | .tagged _ => true
  | .heap a => match s.heap a with
    | some ⟨⟨.uncounted, _, _⟩, _⟩ => true
    | _ => false
  | _ => false

/-- Decode the actual result without guessing a slot or an address. -/
def result? (s : CertiLean.Runtime.State) : SourceValue → Option (SourceAddress × SourceValue)
  | .heap a => match s.heap a with
    | some ⟨⟨.uncounted, tag, _⟩, .task (.finished v)⟩ =>
      if tag = CertiLean.Runtime.SpecialTag.task.encode ∧ fixed s v = true then some (a, v)
      else none
    | _ => none
  | _ => none

/-- Inspect the final table at the actual last lazy publication. -/
def accept (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (order : InitializerOrder) (value : Name → SourceValue)
    (s : CertiLean.Runtime.State) : Bool :=
  order.finalCell?.any fun n => (cells.map Prod.fst).contains n && (result? s (value n)).isSome

variable {s t : CertiLean.Runtime.State} {a : SourceAddress} {v x : SourceValue}

/-- Successful decoding requires the real child object at its own address. -/
theorem fixed_sound (ok : fixed s v = true) : FixedValue s v := by
  cases v with
  | tagged n => exact .tagged n
  | scalar => contradiction
  | heap a =>
    rw [fixed] at ok
    split at ok <;> try contradiction
    rename_i found
    exact .heap found rfl

/-- The decoded root is the required persistent finished task and its
stored value itself has no counted ownership. -/
theorem result_sound (ok : result? s x = some (a, v)) : x = .heap a ∧ At s a v := by
  cases x with
  | tagged | scalar => contradiction
  | heap p =>
    rw [result?] at ok
    split at ok <;> try contradiction
    rename_i found
    split at ok <;> try contradiction
    rename_i saved
    cases ok
    exact ⟨rfl, ⟨_, found, rfl, saved.1, rfl⟩, fixed_sound saved.2⟩

/-- The checked last publication identifies a real slot and payload
even when the final table contains other aliases of the same object. -/
theorem accept_sound {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {order : InitializerOrder} {value : Name → SourceValue}
    (accepted : accept cells order value s = true) :
    ∃ n a v, order.finalCell? = some n ∧ n ∈ cells.map Prod.fst ∧ value n = .heap a ∧ At s a v := by
  obtain ⟨n, last, ok⟩ := (Option.any_eq_true _ _).mp accepted
  obtain ⟨named, ready⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨⟨a, v⟩, result⟩ := Option.isSome_iff_exists.mp ready
  exact ⟨n, a, v, last, List.contains_iff_mem.mp named, result_sound result⟩

/-- Marking changes no payload. The return check excludes a previously
persistent root so the task block follows from the tie at that return. -/
theorem before (mark : CertiLean.Runtime.MarkCell (.heap a) s t)
    (observed : inspect (.heap a) s.heap = true) (held : At t a v) :
    ∃ o, s.heap a = some o ∧ o.header.references ≠ .uncounted ∧
      o.payload = .task (.finished v) := by
  obtain ⟨obj, found, _, _, payload⟩ := held.task
  change CertiLean.Runtime.MarkPersistentRun [.heap a] s [] t at mark
  have same := mark.payload_eq a
  rw [found] at same
  obtain ⟨o, read, eq⟩ := Option.map_eq_some_iff.mp same
  have saved := eq.trans payload
  refine ⟨o, read, ?_, saved⟩
  intro zero
  obtain ⟨⟨rc, tag, size⟩, data⟩ := o
  change rc = .uncounted at zero
  change data = .task (.finished v) at saved
  rw [inspect, read, zero, saved] at observed
  contradiction

end CertiLean.CompCert.V318.Concrete.Runtime.FixedTask
