/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.Slot
public import CertiLean.Tactic.Certify.CheckedTable.BlockFacts

/-!
# Preserving persistent slots through ordinary helpers

Track the representation of each *present*, filled persistent reference.
In particular the invariant makes no assumptions about sites that allocate or
drop unrelated objects. The route laws apply also to bodies with scalar storage.
-/

@[expose] public section

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Model.PersistentRef

namespace CertiLean.Tactic.Certify.PersistentRef

open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Representation of the mutable word of a persistent full reference. -/
def Represented (w : BlockAllocation) (o : CertiLean.Runtime.HeapObject) (m : Memory.State)
    (p : Block) : Prop :=
  o.header.references = .uncounted → ∀ old, o.payload = .ref (some old) →
    ContainerBlock w (.ref (some old)) m p ∧ m.validAccess .int64 p 8 .writable = true

/-- All persistent references in this state that have a value have a writable representation. -/
def Slots := AtBlocks Represented

variable {a : SourceAddress} {old : SourceValue} {o : CertiLean.Runtime.HeapObject}
  {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}

/-- Select a specific receiver using only the logical cell that the read or exchange names. -/
theorem Slots.slot (slots : Slots w s m) (cell : Cell s a o old) : Slot a w s m :=
  ⟨o, old, cell, slots a o cell.found cell.persistent old cell.payload⟩

/-- Slot contents survive a count write, changes of other blocks, and extension of the embedding. -/
theorem represented : BlockFact Represented := by
  refine BlockFact.of_asked (asked := fun rc => rc = .uncounted)
    (kept := fun w payload m p => ∀ old, payload = .ref (some old) →
      ContainerBlock w (.ref (some old)) m p ∧ m.validAccess .int64 p 8 .writable = true) ?_ ?_
  · rintro refs _ (change | ⟨_, change⟩) rfl
    · cases refs with
      | uncounted => rfl
      | stuck => cases change
      | singleThreaded n | multiThreaded n =>
        match n with
        | 0 | 1 | _ + 2 => cases change
    · cases refs with
      | uncounted => rfl
      | stuck => cases change
      | singleThreaded | multiThreaded =>
        rw [CertiLean.Runtime.RefCount.increment] at change
        split at change <;> cases change
  · intro _ _ _ _ _ _ extension headers loads writes _ held v payload
    obtain ⟨container, access⟩ := held v payload
    exact ⟨ContainerBlock.of_load extension headers loads container, (writes 8).trans access⟩

/-- Every ordinary step law is available for this additional invariant. -/
theorem Slots.keeps (ids : ProjectionHeaderClight.Identifiers) (code : Name → Value) :
    RouteKeeps ids code Slots :=
  AtBlocks.routeKeeps ids code represented
    (fun ctor _ _ payload => nomatch ctor.symm.trans payload)
    (fun closure _ _ payload => nomatch closure.symm.trans payload)

/-- Add the representation of persistent references to any existing route invariant. -/
def Along := AtBlocks.Along Represented

variable {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}

/-- Ordinary body instructions preserve the stronger invariant alongside the original one. -/
theorem Along.keeps {ids : ProjectionHeaderClight.Identifiers} {code : Name → Value}
    {scalars : Bool} (keeps : KeepsRouteStep scalars ids code good) :
    KeepsRouteStep scalars ids code (Along good) :=
  keeps.and (Slots.keeps ids code).step

/-- The incremental reference-count law for a tie carrying persistent slots. -/
theorem Along.increment (inc : KeepsIncrementZero good) : KeepsIncrementZero (Along good) :=
  AtBlocks.increment represented inc

/-- A new or replaced heap object has the normal fresh facts and its slot representation. -/
def Fresh := AtBlocks.Fresh Represented

/-- Replacing a heap object preserves all other tracked slots. -/
theorem Along.replace (replace : KeepsReplacement fresh good) :
    KeepsReplacement (Fresh fresh) (Along good) :=
  AtBlocks.alongReplace represented replace

/-- A freshly written full reference has its slot whether or not it has a nonzero count. -/
theorem Along.writable (write : RefCall.Writable fresh good) :
    RefCall.Writable (Fresh fresh) (Along good) := by
  refine ⟨fun held => write.1 held.1, ?_⟩
  intro w o v m p valid payload held writes
  refine ⟨write.2 valid payload held writes, ?_⟩
  intro _ old found
  exact ⟨found ▸ held, writes _ found⟩

end CertiLean.Tactic.Certify.PersistentRef
