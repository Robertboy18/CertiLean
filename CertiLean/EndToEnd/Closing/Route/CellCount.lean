/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.RefCount.KeptFields

/-! # Reference operations during initializer replay -/

namespace CertiLean.EndToEnd.CellReplay
open CertiLean.Runtime

/-- Only update the heap when the reference count changes. -/
def retain (s : State) (n : Nat) (check : Bool) : Value → Option State
  | .tagged _ => if check then some s else none
  | .heap a => do
    let o ← s.heap a
    match o.header.references with
    | .uncounted => return s
    | _ => return s.replaceObject a (o.withReferences (o.header.references.increment n))
  | _ => none

/-- A successful retain is an ordinary checked or unchecked increment. -/
theorem retain_sound {s t : State} {n : Nat} {check : Bool} {v : Value}
    (h : retain s n check v = some t) : Increment v n check false s t := by
  cases v with
  | scalar => contradiction
  | tagged i =>
    cases check <;> simp [retain] at h
    cases h
    exact .taggedChecked ..
  | heap a =>
    obtain ⟨o, found, answer⟩ := Option.bind_eq_some_iff.mp h
    split at answer
    · rename_i frozen
      cases answer
      have step : Increment (.heap a) n check false s _ := .heap found
      have same : o.header.references.increment n = o.header.references := by rw [frozen]; rfl
      rwa [same, State.replaceObject_withReferences_self found] at step
    · cases answer
      exact .heap found

/-- Interpret the release worklist. The count-one case schedules the children
only for payloads with a synchronous release rule. -/
def release : Nat → List Value → State → Option State
  | _, [], s => some s
  | fuel + 1, .tagged _ :: vs, s => release fuel vs s
  | fuel + 1, .heap a :: vs, s => do
    let o ← s.heap a
    match o.header.references with
    | .uncounted => release fuel vs s
    | .singleThreaded 1 => do
      let children ← o.payload.synchronousChildren?
      release fuel (children ++ vs) (s.eraseObject a)
    | _ => do
      let refs ← o.header.references.decrementNonfinal
      release fuel vs (s.replaceObject a (o.withReferences refs))
  | _, _, _ => none

/-- Successful release empties the worklist in the synchronous source semantics. -/
theorem release_sound {fuel : Nat} {vs : List Value} {s t : State}
    (h : release fuel vs s = some t) : SynchronousRelease vs s [] t := by
  induction fuel generalizing vs s with
  | zero =>
    cases vs with
    | nil => cases h; exact .refl ..
    | cons v vs => cases v <;> contradiction
  | succ fuel ih =>
    cases vs with
    | nil => cases h; exact .refl ..
    | cons v vs =>
      cases v with
      | scalar => contradiction
      | tagged => exact .tail (.tagged ..) (ih h)
      | heap a =>
        obtain ⟨o, found, step⟩ := Option.bind_eq_some_iff.mp h
        split at step
        · exact .tail (.uncounted found (by assumption)) (ih step)
        · obtain ⟨children, read, rest⟩ := Option.bind_eq_some_iff.mp step
          rename_i one
          have final : o.header.references.Final := one.symm ▸ RefCount.Final.singleThreaded
          exact .tail (.final found final read) (ih rest)
        · obtain ⟨refs, drop, rest⟩ := Option.bind_eq_some_iff.mp step
          exact .tail (.nonfinal found drop) (ih rest)

/-- Drop one reference using a complete release of the value, including its children. -/
def dropOne (s : State) (check : Bool) : Value → Option State
  | .tagged _ => if check then some s else none
  | .heap a => release 256 [.heap a] s
  | _ => none

/-- Replay never silently discards a release obligation. -/
theorem dropOne_sound {s t : State} {check : Bool} {v : Value}
    (h : dropOne s check v = some t) : ReferenceDecrement v 1 check false none s t := by
  cases v with
  | scalar => contradiction
  | tagged i =>
    cases check <;> simp [dropOne] at h
    cases h
    exact .taggedChecked i 1 rfl s
  | heap a => exact .genericHeap rfl (release_sound h)

/-- A known-layout release clears a field only after its child has been released.
Look the parent up again because a child release can change the heap. -/
def clearField (a : Address) (i : Nat) (s : State) : Option State := do
  let o ← s.heap a
  let .constructor fields _ _ := o.payload | none
  let child ← fields[i]?
  let t ← release 256 [child] s
  let parent ← t.heap a
  let .constructor kept _ _ := parent.payload | none
  if kept[i]? = some child then
    some (t.replaceObject a (parent.withObjectField i Value.erased))
  else none

/-- Both reads of the parent must expose the same child, as in the source field step. -/
theorem clearField_sound {a : Address} {i : Nat} {s t : State}
    (h : clearField a i s = some t) : ConstructorReleaseField a i s t := by
  obtain ⟨o, found, rest⟩ := Option.bind_eq_some_iff.mp h
  split at rest <;> try contradiction
  rename_i fields words bytes payload
  obtain ⟨child, read, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨later, ran, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨parent, kept, rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  rename_i fields' words' bytes' layout
  split at rest <;> try contradiction
  cases rest
  exact .intro found payload read (release_sound ran) kept layout (by assumption)

/-- Clear the declared prefix in order. No field outside that prefix is traversed. -/
def clearFields (a : Address) : Nat → Nat → State → Option State
  | _, 0, s => some s
  | i, n + 1, s => (clearField a i s).bind (clearFields a (i + 1) n)

/-- A traversal gives all the field steps with their intermediate heaps. -/
theorem clearFields_sound {a : Address} {i n : Nat} {s t : State}
    (h : clearFields a i n s = some t) : ConstructorReleaseFields a i n s t := by
  induction n generalizing s i with
  | zero => cases h; exact .zero ..
  | succ _ ih =>
    obtain ⟨_, head, tail⟩ := Option.bind_eq_some_iff.mp h
    exact .succ (clearField_sound head) (ih tail)

/-- Shared constructors use the ordinary worklist. Only a single owner may use
the field count from the compiler and free the parent after the last field. -/
def dropKnown (s : State) (n : Nat) (v : Value) : Option State := do
  let .heap a := v | none
  let o ← s.heap a
  if o.header.references.isExclusive then
    let .constructor fields _ _ := o.payload | none
    if n ≤ fields.length then
      return (← clearFields a 0 n s).eraseObject a
    else none
  else release 256 [v] s

/-- The checked count and heap select the matching known-layout decrement rule. -/
theorem dropKnown_sound {s t : State} {check : Bool} {v : Value} {n : Nat}
    (h : dropKnown s n v = some t) : ReferenceDecrement v 1 check false (some n) s t := by
  cases v with
  | scalar | tagged => contradiction
  | heap a =>
    obtain ⟨o, found, rest⟩ := Option.bind_eq_some_iff.mp h
    split at rest
    · rename_i exclusive
      have one : o.header.references = .singleThreaded 1 := by
        unfold RefCount.isExclusive at exclusive
        split at exclusive <;> first | assumption | contradiction
      split at rest <;> try contradiction
      rename_i fields words bytes layout
      split at rest <;> try contradiction
      obtain ⟨_, run, answer⟩ := Option.bind_eq_some_iff.mp rest
      cases answer
      exact .knownExclusive rfl found layout one (by assumption) (clearFields_sound run)
    · exact .knownShared rfl found (Bool.eq_false_iff.mpr (by assumption)) (release_sound rest)

/-- Persistent decrements have no effect. For ordinary decrements, check the
emitted count and distinguish the generic and known-layout paths. -/
def dropRef (s : State) (v : Value) (n : Nat) (check keep : Bool) (known : Option Nat) :
    Option State :=
  if keep then some s else if n = 1 then
    match known with
    | none => dropOne s check v
    | some k => dropKnown s k v
  else none

/-- The evaluator preserves every parameter of the original decrement. -/
theorem dropRef_sound {s t : State} {v : Value} {n : Nat} {check keep : Bool}
    {known : Option Nat} (h : dropRef s v n check keep known = some t) :
    ReferenceDecrement v n check keep known s t := by
  cases keep
  · simp only [dropRef, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> try contradiction
    subst n
    cases known
    · exact dropOne_sound h
    · exact dropKnown_sound h
  · cases h
    exact .persistent ..

end CertiLean.EndToEnd.CellReplay
