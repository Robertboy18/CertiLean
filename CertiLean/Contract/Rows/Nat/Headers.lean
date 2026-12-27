/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Nat.ArithCounted
public import CertiLean.Contract.Rows.Nat.External
public import CertiLean.Simulation.Concrete.Heap.Header.Alloc
public import CertiLean.Simulation.Concrete.Heap.Header.Keeps
public import CertiLean.Simulation.Concrete.Heap.PayloadHeaderKeeps
public import CertiLean.Simulation.Contract.Counted

/-!
# The headers of the heap objects through the `Nat` runtime calls

* `CallInvariant.others`: beside every invariant of the calls of the table of the exported `Nat`
  runtime functions (`CallInvariant`), at every ghost whose reading of a block as a big number
  gives the header of a big number at that block (the headed ghosts,
  `MpzGhost.headed_mpzHeader`), the header tags of the heap objects other than constructors
  (`OtherHeaders`) are again an invariant of these calls: the steps that keep every existing
  block keep them (`OtherHeaders.keepsPreserveTarget`), and the fresh big number of a call has
  the big number tag in the header that the ghost reads (`OtherHeaders.allocate`,
  `HeaderTagRelation.ofMpzHeader`). So `natCallsRefineAt` gives the refinement of these calls
  under the invariant with `OtherHeaders`, the premise of the run of the `lean_obj_tag` callee on
  a discriminant of any kind (`ObjectTagCalleeRuns.of_others`).
* `CallInvariant.withPayloadHeaders`: beside every invariant of the calls of the table under the
  counts (`WithCounts`), the headers of the heap objects that a selection `select` picks
  (`PayloadHeaders`) are again an invariant of these calls when `select` picks no big number (the
  strings, scalar arrays, files and locks, `Payload.ScalarOf.not_mpz`): the steps that keep every
  existing block keep them (`PayloadHeaders.preserveTarget`), and the fresh object of a call is a
  big number (`PayloadHeaders.allocate`). So `natCallsRefineAt` gives the refinement of these calls
  under the counts and the invariant with the headers of the strings, scalar arrays, files and
  locks, the premise of the release of such an object on the counted route.
* `PayloadHeaders.natArithKeeps`: the same headers have the laws of the counted Nat arithmetic
  (`NatArithRun.NatArithKeeps`), the tie premise of the calls of the modeled externs under the MPZ
  tie and the counts (`CalleeEntryReady.countedNatArithPrimitivesRefineAtAnd`): the steps that
  keep every existing block, the fresh big number, and the increment of a retained argument, which
  writes only the count word of its block (`SpecialHeader.iff_of_storeCount`).

It holds for every program, runtime, ghost, entry world, invariant and selection.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.NatExternal

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- **`OtherHeaders` beside every invariant of the calls of the table.** At a ghost whose reading
of a block as a big number gives the header of a big number there (`header`), `good` and
`OtherHeaders` together are an invariant of the calls of the table whenever `good` is one. -/
theorem CallInvariant.others {projectionIds : ProjectionHeaderClight.Identifiers}
    {ghost : MpzGhost} {entry : BlockAllocation}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (invariant : CallInvariant projectionIds ghost entry good)
    (header :
      ∀ ⦃memory : Memory.State⦄ ⦃block : Block⦄ ⦃value : Int⦄,
        ghost.mpzOf memory block = some value → MpzHeader memory block) :
    CallInvariant projectionIds ghost entry fun allocation state memory =>
      good allocation state memory ∧ OtherHeaders allocation.embedding state.heap memory where
  tie _ _ _ both := invariant.tie both.1
  keeps _ _ _ _ _ _ relation both extension preserved :=
    ⟨invariant.keeps relation both.1 extension preserved,
      OtherHeaders.keepsPreserveTarget relation extension preserved both.2⟩
  grows _ _ _ _ _ _ _ relation both extension laterNext preserved reading count writable :=
    ⟨invariant.grows relation both.1 extension laterNext preserved reading count writable,
      both.2.allocate relation extension preserved fun valid =>
        HeaderTagRelation.ofMpzHeader (header reading) valid⟩

/-- **`PayloadHeaders` beside every invariant of the calls of the table under the counts.** When
`select` picks no big number (`mpz`), `WithCounts headroom` of `good` and `PayloadHeaders select
counted` together is an invariant of the calls of the table whenever `WithCounts headroom good`
is one: the headers survive the steps that keep every existing block
(`PayloadHeaders.preserveTarget`) and the allocation of the fresh big number of a call
(`PayloadHeaders.allocate`). -/
theorem CallInvariant.withPayloadHeaders {projectionIds : ProjectionHeaderClight.Identifiers}
    {ghost : MpzGhost} {entry : BlockAllocation} {headroom : Nat}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {select : CertiLean.Runtime.Payload → CertiLean.Runtime.SpecialTag → Prop}
    {counted : Bool}
    (invariant : CallInvariant projectionIds ghost entry (WithCounts headroom good))
    (mpz : ∀ value kind, ¬ select (.mpz value) kind) :
    CallInvariant projectionIds ghost entry (WithCounts headroom fun allocation state memory =>
      good allocation state memory ∧ PayloadHeaders select counted allocation state memory) where
  tie _ _ _ held := invariant.tie ⟨held.1, held.2.1⟩
  keeps _ _ _ _ _ _ relation held extension preserved :=
    have kept := invariant.keeps relation ⟨held.1, held.2.1⟩ extension preserved
    ⟨kept.1, kept.2, held.2.2.preserveTarget relation extension preserved⟩
  grows _ _ _ _ _ _ _ relation held extension laterNext preserved reading count writable :=
    have grown :=
      invariant.grows relation ⟨held.1, held.2.1⟩ extension laterNext preserved reading count
        writable
    ⟨grown.1, grown.2, held.2.2.allocate relation extension preserved
      fun kind selected _ => absurd selected (mpz _ kind)⟩

/-- **`PayloadHeaders` has the laws of the counted Nat arithmetic** when `select` picks no big
number (`mpz`): the headers survive the steps that keep every existing block
(`PayloadHeaders.keepsPreserveTarget`), the allocation of a fresh big number
(`PayloadHeaders.allocate`), and the increment of a retained heap object followed by its count
write, which stores the count word of the block of that object (`SpecialHeader.iff_of_storeCount`)
and no other block of the heap (`Memory.State.store_agreesAt_of_ne`), in every memory that agrees
at the blocks that were valid. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.PayloadHeaders.natArithKeeps
    {select : CertiLean.Runtime.Payload → CertiLean.Runtime.SpecialTag → Prop}
    {counted : Bool} (mpz : ∀ value kind, ¬ select (.mpz value) kind) :
    NatArithRun.NatArithKeeps (PayloadHeaders select counted) where
  keeps := PayloadHeaders.keepsPreserveTarget
  grows _ _ _ _ _ _ _ _ headers relation preserved extension :=
    headers.allocate relation extension preserved fun kind selected _ =>
      absurd selected (mpz _ kind)
  retained _ address state _ _ allocation _ _ _ _ _ step relation headers extension preserved effect
      agrees := by
    cases step with
    | heap lookup =>
      obtain ⟨_, _, effect⟩ := effect
      intro other candidate kind found selected isCounted _
      by_cases here : other = address
      · subst here
        simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert,
          ite_true, Option.some.injEq] at found
        subst found
        have valid := relation.heapBlockValid lookup
        rw [extension.toBlock_eq (relation.heapAddressBelow lookup)]
        refine (SpecialHeader.iff_of_agreesAt (agrees _ valid)).mpr ?_
        have body := (SpecialHeader.iff_of_agreesAt (preserved.agrees _ valid)).mpr
          (headers _ _ kind lookup selected (fun countedTrue uncounted => isCounted countedTrue
            (by simp [CertiLean.Runtime.HeapObject.withReferences, uncounted,
              CertiLean.Runtime.RefCount.increment]))
            (relation.heapAddressBelow lookup))
        rcases effect with stored | ⟨-, rfl⟩
        · exact (SpecialHeader.iff_of_storeCount stored).mpr body
        · exact body
      · have old : state.heap other = some candidate := by
          simpa only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert,
            here, ↓reduceIte] using found
        have valid := relation.heapBlockValid old
        have distinct : allocation.embedding other ≠ allocation.embedding address := fun same =>
          here (allocation.embedding.injective_below (relation.heapAddressBelow old)
            (relation.heapAddressBelow lookup) same)
        rw [extension.toBlock_eq (relation.heapAddressBelow old)]
        refine (SpecialHeader.iff_of_agreesAt (agrees _ valid)).mpr ?_
        have body := (SpecialHeader.iff_of_agreesAt (preserved.agrees _ valid)).mpr
          (headers _ _ kind old selected isCounted (relation.heapAddressBelow old))
        rcases effect with stored | ⟨-, rfl⟩
        · exact (SpecialHeader.iff_of_agreesAt
            (Memory.State.store_agreesAt_of_ne distinct stored)).mpr body
        · exact body

end CertiLean.Tactic.Header.NatExternal
