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

end CertiLean.EndToEnd.CellReplay
