/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.RootsReached

/-! # Projection paths supplied by a reached caller frame -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {program : CheckedProgram} {code : Name → Value} {closures : Bool}
    {keep : Param .impure → Bool} {spines : List (FVarId × List Nat)}

/-- The two possible payloads in a heap reached by closure placements and constructors. -/
def PlacedKinds (s : CertiLean.Runtime.State) : Prop :=
  ∀ a o, s.heap a = some o →
    (∃ vs us bs, o.payload = .constructor vs us bs) ∨
    (∃ f n vs, o.payload = .closure f n vs)

/-- Constructor or closure allocation keeps the property at every address. -/
theorem PlacedKinds.allocate {s : CertiLean.Runtime.State} {p : CertiLean.Runtime.HeapObject}
    (held : PlacedKinds s)
    (kind : (∃ vs us bs, p.payload = .constructor vs us bs) ∨
      (∃ f n vs, p.payload = .closure f n vs)) : PlacedKinds (s.allocate p).1 := by
  intro a o lookup
  change (s.heap.insert s.next p) a = some o at lookup
  by_cases eq : a = s.next
  · rw [eq, CertiLean.Runtime.Heap.insert_self] at lookup
    cases Option.some.inj lookup
    exact kind
  exact held a o ((CertiLean.Runtime.Heap.insert_other _ _ _ _ eq).symm.trans lookup)

/-- The initial world has no statics and hence no objects. Every later
allocation installs a constructor or closure. Scalar stores preserve this distinction. -/
theorem ClosureEntryReached.kinds {a s m}
    (h : ClosureEntryReached program code a s m) : PlacedKinds s := by
  induction h with
  | initial _ world =>
    intro a o found
    simp only [GroundStatics.initialSourceOf] at found
    split at found
    · rename_i lt
      obtain ⟨_, mem, _⟩ := world.2.2.2.2.2.2 a lt
      nomatch mem
    · contradiction
  | place _ _ _ _ _ _ _ _ _ ih => exact ih.allocate (.inr ⟨_, _, _, rfl⟩)
  | construct _ _ _ _ _ _ _ ih => exact ih.allocate (.inl ⟨_, _, _, rfl⟩)
  | setScalar _ step ih =>
    intro a o found
    rcases step.object_cases found with same | ⟨_, _, _, _, _, _, _, _, _, ctor⟩
    · exact ih a o same
    · exact .inl ⟨_, _, _, ctor⟩

/-- All parameters on which the path checker relies must belong to the kept frame. -/
def pathsKept (keep : Param .impure → Bool) (spines : List (FVarId × List Nat))
    (params : List (Param .impure)) : Bool :=
  params.all fun p => keep p || !(spines.any fun s => s.1 == p.fvarId)

/-- A tracked parameter names one of the roots. -/
private theorem path_mem {params : List (Param .impure)} {vs : List CertiLean.Runtime.Value}
    (ok : pathsKept keep spines params = true) {p v is}
    (z : (p, v) ∈ params.zip vs) (tracked : (p.fvarId, is) ∈ spines) :
    v ∈ keptArguments keep params vs := by
  induction params generalizing vs with
  | nil => simp at z
  | cons hd rest ih =>
    cases vs with
    | nil => simp at z
    | cons w tail =>
      simp only [pathsKept, List.all_cons, Bool.and_eq_true] at ok
      rw [List.zip_cons_cons] at z
      rcases List.mem_cons.mp z with eq | z
      · cases eq
        have somePath : spines.any (fun s => s.1 == p.fvarId) = true :=
          List.any_eq_true.mpr ⟨_, tracked, beq_self_eq_true _⟩
        simp [keptArguments, show keep p = true from by simpa [somePath] using ok.1]
      · have tailMem := ih ok.2 z
        rw [keptArguments]
        split
        · exact List.mem_cons_of_mem _ tailMem
        · exact tailMem

/-- All paths from an owned argument of a reached heap have placed blocks. -/
theorem ClosureEntryReached.blocks {a s m vs v}
    (reached : ClosureEntryReached program code a s m)
    (ready : CertiLean.Runtime.ArgumentsReady vs s closures) (mem : v ∈ vs) :
    FieldBlocks s v := by
  intro b path
  obtain ⟨o, found, _⟩ := ready.1 b (path.reaches ready.2.2.1 (fun _ eq => .root (eq ▸ mem)))
  exact ⟨o, found, reached.kinds b o found⟩

/-- Derive the paths in a reached frame directly from ownership of the parameters. -/
theorem ClosureEntryReached.paths {a s m params vs}
    (reached : ClosureEntryReached program code a s m)
    (ready : CertiLean.Runtime.ArgumentsReady (keptArguments keep params vs) s closures)
    (ok : pathsKept keep spines params = true) :
    ParameterPaths true spines s params vs := by
  intro p v z is tracked
  exact reached.blocks ready (path_mem ok z tracked)

/-- Every path from a root visits only blocks placed by the reached heap. -/
theorem ClosureRootsReached.blocks {a s m vs v}
    (roots : ClosureRootsReached program code closures a s m vs) (mem : v ∈ vs) :
    FieldBlocks s v :=
  roots.entry.blocks roots.argumentsReady mem

/-- Reachability, including the ownership count of each root, supplies the
entire path invariant. Unvisited subtrees need no constructor or tag restriction. -/
theorem ClosureRootsReached.paths {a s m params vs}
    (roots : ClosureRootsReached program code closures a s m (keptArguments keep params vs))
    (ok : pathsKept keep spines params = true) :
    ParameterPaths true spines s params vs :=
  roots.entry.paths roots.argumentsReady ok

end CertiLean.EndToEnd
