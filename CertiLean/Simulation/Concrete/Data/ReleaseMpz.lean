/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.Release
public import CertiLean.Simulation.Contract

/-!
# The headed ghost of big numbers

The ghost reading of big numbers (`MpzGhost`) is abstract, so it does not say that the block of a
source big number holds the header that `lean_del_core` reads (`MpzHeader`, the premise of the
final release of a big number, `LocatedEntryRelation.exists_finalReleaseStep_of_mpz`). This
module restricts a ghost to the blocks with that header:

* `MpzGhost.headed ghost`: the ghost that reads a block as `ghost` does where the block has the
  header and reads no big number elsewhere. `MpzGhost.Framed.headed`: it has the frame law when
  `ghost` has it, so every law of a framed ghost (`MpzTied` across the count steps, the contract
  rules) holds at it. `MpzGhost.Ties.mpzHeader`: a headed ghost that ties a source heap gives the
  header of the block of every big number of the heap.

All results hold for every memory, block, ghost and source heap.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace MpzGhost

open Classical in
/--
The ghost that reads the block `block` of `memory` as `ghost` does where the block has the header
of a big number (`MpzHeader memory block`), and reads no big number at a block without it.
-/
noncomputable def headed (ghost : MpzGhost) : MpzGhost where
  mpzOf memory block := if MpzHeader memory block then ghost.mpzOf memory block else none

/-- A big number that the headed ghost reads has the header. -/
theorem headed_mpzHeader {ghost : MpzGhost} {memory : Memory.State} {block : Block}
    {value : Int} (read : ghost.headed.mpzOf memory block = some value) :
    MpzHeader memory block := by
  by_cases header : MpzHeader memory block
  · exact header
  · simp only [headed, header, ↓reduceIte, reduceCtorEq] at read

/-- The headed ghost of a framed ghost is framed: the header and the reading of `ghost` both
depend on the block only and not on its count word. -/
theorem Framed.headed {ghost : MpzGhost} (framed : ghost.Framed) : ghost.headed.Framed where
  agrees := by
    intro memory later block agreement
    have same := SpecialHeader.iff_of_agreesAt (kind := .mpz) agreement
    by_cases header : MpzHeader memory block
    · simp only [MpzGhost.headed, header, same.mpr header, ↓reduceIte,
        framed.agrees agreement]
    · simp only [MpzGhost.headed, header, mt same.mp header, ↓reduceIte]
  count := by
    intro memory later block word stored
    have same := SpecialHeader.iff_of_storeCount (kind := .mpz) stored
    by_cases header : MpzHeader memory block
    · simp only [MpzGhost.headed, header, same.mpr header, ↓reduceIte,
        framed.count stored]
    · simp only [MpzGhost.headed, header, mt same.mp header, ↓reduceIte]

/-- A headed ghost that ties a source heap gives the header of the block of every big number of
the heap. -/
theorem Ties.mpzHeader {ghost : MpzGhost} {allocation : BlockAllocation}
    {heap : CertiLean.Runtime.Heap} {memory : Memory.State} {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject} {value : Int}
    (ties : ghost.headed.Ties allocation heap memory) (below : address < allocation.sourceNext)
    (lookup : heap address = some object) (payload : object.payload = .mpz value) :
    MpzHeader memory (allocation.embedding address) :=
  headed_mpzHeader (ties below lookup payload)

end MpzGhost

end CertiLean.CompCert.V318.Concrete.Runtime
