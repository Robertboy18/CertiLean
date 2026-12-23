/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.RouteTie
import CertiLean.Tactic.Certify.ByteArrayReads
import CertiLean.Tactic.Header.DivExactCalls
import CertiLean.Tactic.Header.NatAbs
import CertiLean.Tactic.Header.NatArithCountedModule

/-!
# The calls of the contract tables keep the tie of a counted body

A call of a contract table keeps the source state, allocates a big number, or retains an argument
with one more reference. `TableKeeps ghost entry good` has the laws of a tie at these three steps:
it gives the big numbers of the ghost, and it survives an increment, a jump and the allocation of a
big number that the ghost reads (`FreshMpz`). Every table refines under the counts and every such
tie:

| table | theorem |
|---|---|
| the exported `Nat` functions | `NatExternal.natCallsRefineAtWith` at `TableKeeps.callInvariant` |
| the Nat arithmetic of `lean.h` | `CalleeEntryReady.natArithPrimitivesRefineAtTable` |
| the exact quotients of `Nat` and `Int` | `TableKeeps.exactCallsRefineAt` |
| the reads of arrays, strings and thunks | `ReadTie.tableCallsRefineAt_of_gives` |
| the reads of byte arrays | `ByteArrayCall.byteArrayCallsRefineAt` |

The last two change no big number, so they need only the tie that they read (`ReadTie`,
`PayloadTie ByteArrayHeld`) and, for the owned reads, the law of an increment.

* `RouteTie.tableKeeps`: the tie of a counted body has these laws at a headed ghost, at every
  `need`. A headed ghost gives the header of a new big number, so the header tags (`OtherHeaders`)
  survive its allocation.
* `KeepsJumpUp.retained`: a retained argument needs no law of its own. The increment of the call is
  replayed in the memory before the call (`IncrementMemory.of_agreesAt`), and a jump reaches the
  memory after it.
* `TableKeeps.natArithKeepsNext`: the laws of the counted Nat arithmetic do not mention the header
  of the new object, so they hold of `AtGhost ghost good`, the tie `good` at the states that the
  ghost reads. Every state of a call is one (`ClightCallRunAt.of_related`).

All results hold for every program, world, ghost of the route and tie with the laws.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header
open CertiLean.Source.Model (intObject)
open CertiLean.Tactic.Certify.ArrayCall (ReadTie)
open CertiLean.Tactic.Certify.ByteArrayCall
  (PayloadTie ByteArrayHeld byteArrayHeld_agrees PayloadTie.keepsAllocation)

/-! ## A retained argument -/

/-- The count write of an increment at a memory is also one at every memory that agrees with it at
the block, and the results agree at the block. -/
theorem RefCountRuntimeLayer.IncrementMemory.of_agreesAt {memory later incremented : Memory.State}
    {block : Block} {n : USize} (agreement : memory.AgreesAt later block)
    (effect : RefCountRuntimeLayer.IncrementMemory later block n incremented) :
    ∃ replayed, RefCountRuntimeLayer.IncrementMemory memory block n replayed ∧
      replayed.AgreesAt incremented block := by
  obtain ⟨rc, counted, effect⟩ := effect
  have read : DecRef.CountAt memory block Offset.zero rc := by
    unfold DecRef.CountAt at counted ⊢
    rwa [agreement.load]
  rcases effect with stored | ⟨unchanged, rfl⟩
  · obtain ⟨replayed, direct, agrees⟩ := agreement.exists_store stored
    exact ⟨replayed, ⟨rc, read, .inl direct⟩, agrees⟩
  · exact ⟨memory, ⟨rc, read, .inr ⟨unchanged, rfl⟩⟩, agreement⟩

/-- **A tie that survives an increment and a jump survives a call that retains its argument**: the
call reaches a memory that keeps the existing blocks, increments the count of the argument there,
and ends in a memory that agrees at every block that was valid before. -/
theorem KeepsJumpUp.retained
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (jump : KeepsJumpUp good) (increment : KeepsIncrementZero good)
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop} {address : SourceAddress}
    {state finalState : CertiLean.Runtime.State} {allocation laterAllocation : BlockAllocation}
    {memory bodyMemory callMemory laterMemory : Memory.State}
    (step : CertiLean.Runtime.Increment (.heap address) 1 true false state finalState)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (preserved : memory.PreservesExistingBlocks bodyMemory)
    (effect : RefCountRuntimeLayer.IncrementMemory bodyMemory (allocation.embedding address) 1
      callMemory)
    (agrees : ∀ block, memory.validBlock block → callMemory.AgreesAt laterMemory block)
    (frontier : laterMemory.nextBlock = callMemory.nextBlock)
    (holds : good allocation state memory) : good laterAllocation finalState laterMemory := by
  have small : (1 : USize) ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX := by
    rw [USize.le_iff_toNat_le, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
    simp
  have counted : CertiLean.Runtime.Increment (.heap address) (1 : USize).toNat true false state
      finalState := by
    rw [USize.toNat_one]
    exact step
  cases step with
  | heap lookup =>
    have valid := relation.heapBlockValid lookup
    obtain ⟨replayed, direct, same⟩ := effect.of_agreesAt (preserved.agrees _ valid)
    refine jump (AllocationStateRelation.increment relation small counted direct) rfl extension ?_
      (fun other object found => ?_) (increment relation small counted direct holds)
    · rw [direct.nextBlock_eq, frontier, effect.nextBlock_eq]
      exact preserved.frontierMonotone
    · by_cases here : other = address
      · subst here
        exact same.trans (agrees _ valid)
      · have old : state.heap other = some object := by
          simpa [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, here]
            using found
        have oldValid := relation.heapBlockValid old
        have apart : allocation.embedding other ≠ allocation.embedding address := fun equal =>
          here (allocation.embedding.injective_below (relation.heapAddressBelow old)
            (relation.heapAddressBelow lookup) equal)
        exact (((direct.agreesAt_of_ne apart).symm.trans (preserved.agrees _ oldValid)).trans
          (effect.agreesAt_of_ne apart)).trans (agrees _ oldValid)

/-! ## The laws at the tables -/

/-- The new object is a big number with one reference, and the ghost reads it at its block. -/
def FreshMpz (ghost : MpzGhost) (_ : BlockAllocation) (object : CertiLean.Runtime.HeapObject)
    (memory : Memory.State) (block : Block) : Prop :=
  ∃ value : Int, object = intObject value ∧ ghost.mpzOf memory block = some value

/-- **The laws of a tie at the calls of the contract tables**: it gives the big numbers of the ghost
(`tie`), and it survives an increment with its count write (`increment`), a jump (`jump`) and the
allocation of a big number that the ghost reads at its block (`mpz`). -/
structure TableKeeps (ghost : MpzGhost) (entry : BlockAllocation)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  tie : ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄ ⦃memory : Memory.State⦄,
    good allocation state memory → MpzTied ghost entry allocation state memory
  increment : KeepsIncrementZero good
  jump : KeepsJumpUp good
  mpz : KeepsAllocation (FreshMpz ghost) good

/-- The tie `good` at the states whose heap lies below the source frontier of the world and whose
big numbers the ghost reads. Every state of a call under the tie of the ghost is one. -/
def AtGhost (ghost : MpzGhost)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State) :
    Prop :=
  (∀ address object, state.heap address = some object → address < allocation.sourceNext) →
    ghost.Ties allocation state.heap memory → good allocation state memory

/-- A ghost that reads the big numbers of a later heap reads those of the earlier one, when the
objects of the earlier heap have their payloads in the later one and the ghost reads their blocks as
before. -/
theorem MpzGhost.Ties.of_later {ghost : MpzGhost} {allocation laterAllocation : BlockAllocation}
    {heap laterHeap : CertiLean.Runtime.Heap} {memory laterMemory : Memory.State}
    (ties : ghost.Ties laterAllocation laterHeap laterMemory)
    (extension : allocation.Extends laterAllocation)
    (kept : ∀ address object, heap address = some object →
      (∃ found, laterHeap address = some found ∧ found.payload = object.payload) ∧
        ghost.mpzOf laterMemory (allocation.embedding address) =
          ghost.mpzOf memory (allocation.embedding address)) :
    ghost.Ties allocation heap memory := by
  intro address object value below lookup payload
  obtain ⟨⟨found, laterLookup, same⟩, reading⟩ := kept address object lookup
  rw [← reading, ← extension.toBlock_eq below]
  exact ties (Nat.lt_of_lt_of_le below extension.sourceBound) laterLookup (same.trans payload)

namespace TableKeeps

variable {ghost : MpzGhost} {entry : BlockAllocation}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- **A tie with the laws of the tables has those of the counted Nat arithmetic at the states that
the ghost reads** (`AtGhost`), at every framed ghost. -/
theorem natArithKeepsNext (framed : ghost.Framed) (laws : TableKeeps ghost entry good) :
    NatArithRun.NatArithKeepsNext (AtGhost ghost good) where
  keeps := fun relation extension preserved holds _ ties =>
    KeepsJumpUp.keepsPreserveTarget laws.jump relation extension preserved
      (holds (fun _ _ => relation.heapAddressBelow)
        (ties.of_later extension fun _ object found =>
          ⟨⟨object, found, rfl⟩,
            framed.agrees (preserved.agrees _ (relation.heapBlockValid found))⟩))
  grows := fun n _ _ _ _ state _ _ holds relation preserved extension below ties =>
    laws.mpz relation rfl extension preserved.frontierMonotone
      (fun _ _ found => preserved.agrees _ (relation.heapBlockValid found))
      ⟨n, rfl, ties (below _ _ (state.allocate_lookup _)) (state.allocate_lookup _) rfl⟩
      (holds (fun _ _ => relation.heapAddressBelow)
        (ties.of_later extension fun address object found =>
          ⟨⟨object, (state.allocate_preserves_lookup _ address fun equal =>
              Nat.lt_irrefl _ (equal ▸ relation.sourceWellFormed.heapBelowNext _ _ found)).trans
                found, rfl⟩,
            framed.agrees (preserved.agrees _ (relation.heapBlockValid found))⟩))
  retained := fun _ address state _ _ allocation _ _ _ _ _ step relation holds extension preserved
      effect agrees frontier _ ties =>
    KeepsJumpUp.retained laws.jump laws.increment step relation extension preserved effect agrees
      frontier (holds (fun _ _ => relation.heapAddressBelow)
        (ties.of_later extension fun other object found => by
          have valid := relation.heapBlockValid found
          refine ⟨?_, (framed.agrees (agrees _ valid)).trans
            ((framed.incrementMemory effect _).trans (framed.agrees (preserved.agrees _ valid)))⟩
          cases step with
          | heap lookup =>
            by_cases here : other = address
            · subst here
              cases found.symm.trans lookup
              exact ⟨_, CertiLean.Runtime.Heap.insert_self _ _ _, rfl⟩
            · exact ⟨object, (CertiLean.Runtime.Heap.insert_other _ _ _ _ here).trans found,
                rfl⟩))

/-- The counts and a tie with the laws of the tables survive the allocation of a big number that the
ghost reads and whose writable count field holds 1. -/
theorem withCounts_grows (laws : TableKeeps ghost entry good)
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State} {value : Int}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (held : WithCounts 0 good allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (preserved : memory.PreservesExistingBlocks laterMemory)
    (reading : ghost.mpzOf laterMemory (laterAllocation.embedding allocation.sourceNext) =
      some value)
    (count : DecRef.CountAt laterMemory (laterAllocation.embedding allocation.sourceNext)
      Offset.zero 1)
    (writable : laterMemory.validAccess .int32 (laterAllocation.embedding allocation.sourceNext) 0
      .writable = true) :
    WithCounts 0 good laterAllocation (state.allocate (intObject value)).1 laterMemory :=
  ⟨held.1.allocateAt relation extension preserved ⟨1, count, Nat.one_pos, by decide⟩
      (show 1 + 0 < 2 ^ 31 by decide) writable,
    laws.mpz relation rfl extension preserved.frontierMonotone
      (fun _ _ found => preserved.agrees _ (relation.heapBlockValid found))
      ⟨value, rfl, by rw [relation.sourceNext_eq]; exact reading⟩ held.2⟩

/-- The counts and a tie with the laws of the tables survive a step that keeps the source state and
every existing block. -/
theorem withCounts_keeps (laws : TableKeeps ghost entry good)
    {ids : ProjectionHeaderClight.Identifiers} {state : CertiLean.Runtime.State}
    ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
    ⦃memory laterMemory : Memory.State⦄
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (held : WithCounts 0 good allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (preserved : memory.PreservesExistingBlocks laterMemory) :
    WithCounts 0 good laterAllocation state laterMemory :=
  ⟨held.1.preserveTarget relation extension preserved,
    KeepsJumpUp.keepsPreserveTarget laws.jump relation extension preserved held.2⟩

/-- **The calls of the exported `Nat` functions keep the counts and the tie**: the premise of
`NatExternal.natCallsRefineAtWith`. -/
theorem callInvariant (laws : TableKeeps ghost entry good)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    NatExternal.CallInvariant projectionIds ghost entry (WithCounts 0 good) where
  tie := fun _ _ _ held => laws.tie held.2
  keeps := fun _ _ _ _ _ _ relation held extension preserved =>
    laws.withCounts_keeps relation held extension preserved
  grows := fun _ _ _ _ _ _ _ relation held extension _ preserved reading count writable =>
    laws.withCounts_grows relation held extension preserved reading count writable

end TableKeeps

/-- **A new big number that a headed ghost reads at its block meets the conditions of the tie**: it
is counted once and its block has the header of a big number, hence its tag. -/
theorem RouteTie.Fresh.bigNumber {need : RouteNeeds} {code : Name → Value} {strings : Prop}
    {ghost : MpzGhost} {allocation : BlockAllocation} {value : Int} {memory : Memory.State}
    {block : Block} (reading : ghost.headed.mpzOf memory block = some value) :
    RouteTie.Fresh need code strings ghost.headed allocation (intObject value) memory block where
  released := fun _ => .inr (.inr ⟨1, rfl, .inr (.inr (.inl ⟨rfl, _, rfl⟩))⟩)
  mpz := fun _ payload => by cases payload; exact reading
  others := fun _ _ valid =>
    HeaderTagRelation.ofMpzHeader (MpzGhost.headed_mpzHeader reading) valid

/-- **The tie of a counted body has the laws of the tables**, at every framed ghost with the headers
and every `need`. -/
theorem RouteTie.tableKeeps {need : RouteNeeds} {code : Name → Value} {strings : Prop}
    {ghost : MpzGhost} {entry : BlockAllocation} (framed : ghost.Framed) :
    TableKeeps ghost.headed entry (RouteTie need code strings ghost.headed entry) where
  tie := fun _ _ _ tied => tied.mpz
  increment := (step (projectionIds := EndToEnd.dispatcherIds) framed.headed).increment
  jump := (step (projectionIds := EndToEnd.dispatcherIds) framed.headed).jump
  mpz := (keepsAllocation framed.headed).mono fun _ _ _ _ isFresh => by
    obtain ⟨_, rfl, reading⟩ := isFresh
    exact .bigNumber reading

/-! ## The tables -/

/-- **The calls of the exact quotients refine under the counts and every tie with the laws of the
tables**, at every ghost of the route. In every program with `DivExact.Slices`, at a runtime with
the adapted `lean_is_scalar`, the contracts of the layer and those of both families at `ghost`, the
calls of `Source.Model.ExactOp.table` refine under `WithCounts 0 good`, at every call relation `R`
within the closed calls over primitives `q` with the table (`closed`), where `q` has no call of a
name of the table that `primitives` has none of (`lift`). `DivExact.Slices.refine` is the same at
the ghost `MpzGhost.withWord` and its tie alone. -/
theorem TableKeeps.exactCallsRefineAt {program : CheckedProgram} {runtime : Runtime.Interface}
    (slices : DivExact.Slices program) (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    (layer : ContractLayer.Includes runtime ghost)
    (natContracts : ContractLayer.IncludesOf Contract.NatDivExact.family.entries runtime ghost)
    (intContracts : ContractLayer.IncludesOf Contract.IntDivExact.callEntries runtime ghost)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : TableKeeps ghost entry good) {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {caller : Clight.Function} {P : List (Decl .impure)}
    {primitives q : CertiLean.Runtime.Primitives}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (lift :
      ∀ op values state finalState result,
        ¬ primitives.call (Source.Model.ExactOp.name op) values state finalState result →
          ¬ q.call (Source.Model.ExactOp.name op) values state finalState result)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (q.withTable Source.Model.ExactOp.table).call Source.Model.enter Source.Model.leave
          name arguments state finalState result) :
    TableCallsRefineAt Source.Model.ExactOp.table (WithCounts 0 good) program runtime projectionIds
      P primitives directContext caller R :=
  TableCallsRefineAt.of_runs (fun op => .internal (DivExact.lp64Function op))
    (fun op => (DivExact.lp64Function op).parameters.map Prod.snd) (fun _ => ⟨_, _, rfl⟩)
    (fun _ _ _ _ _ step => Source.Model.ExactOp.Step.reads step) lift
    (fun op id f h mem => (slices op id f h mem).1) closed
    fun op id f h mem => fun step typed => by
      have slice := (slices op id f h mem).2
      cases op with
      | nat =>
        obtain ⟨a, b, va, vb, p, rfl, ha, hb, dvd, evaluation⟩ := step
        exact ClightCallRunAt.fundefCallRunAt
          (NatArithRun.clightCallRunAt_ofEvaluation (family := Contract.NatDivExact.family) ha hb
            (fun _ _ _ memory _ _ reads => NatDivExact.Slice.divExactReturns slice isScalar layer
              natContracts route.framed memory dvd reads)
            (fun _ _ _ _ relation held preserved => NatArithRun.mpzTied_reads
              Contract.NatDivExact.family relation (laws.tie held.2) preserved)
            (fun _ _ _ _ _ relation held extension preserved =>
              laws.withCounts_keeps relation held extension preserved)
            (fun _ _ allocates _ _ _ _ _ relation held extension _ preserved reading count
                writable => by
              subst allocates
              exact laws.withCounts_grows relation held extension preserved reading count writable)
            evaluation typed)
      | int =>
        obtain ⟨a, b, va, vb, p, rfl, ha, hb, dvd, built⟩ := step
        exact ClightCallRunAt.fundefCallRunAt
          (IntArithRun.clightCallRunAt_ofResult
            (fun _ _ memory _ relation held related => by
              cases related with
              | cons relatedX rest =>
                cases rest with
                | cons relatedY rest =>
                  cases rest
                  exact IntDivExact.Slice.divExactReturns slice isScalar layer intContracts
                    route.framed memory dvd fun _ preserved =>
                      have arith := NatArithRun.mpzTied_reads Contract.IntArith.family relation
                        (laws.tie held.2) preserved
                      have exacts := NatArithRun.mpzTied_reads Contract.IntDivExact.family relation
                        (laws.tie held.2) preserved
                      ⟨arith.1, exacts.1, MpzGhost.intOf_of_intRep arith.2 ha relatedX,
                        MpzGhost.intOf_of_intRep arith.2 hb relatedY⟩)
            (fun _ _ _ _ _ relation held extension preserved =>
              laws.withCounts_keeps relation held extension preserved)
            (fun _ _ allocates _ _ _ _ _ relation held extension _ preserved reading count
                writable => by
              subst allocates
              exact laws.withCounts_grows relation held extension preserved reading count writable)
            built typed)

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Tactic.Certify.ArrayCall

open Lean.Compiler.LCNF (Decl)
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- **The reads of the `Array` table refine under the counts and every tie that gives the read tie**
(`gives`) and survives an increment (`keeps`): `ReadTie.tableCallsRefineAt_of_reads`, whose other
tie is the whole one. -/
theorem ReadTie.tableCallsRefineAt_of_gives
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsIncrementZero good)
    {program : CheckedProgram}
    (gives : ∀ ⦃allocation state memory⦄, good allocation state memory →
      ReadTie (StringsDefined program) allocation state memory)
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {directContext : Direct.Context} {caller : Clight.Function} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {R : Source.CallRel (Runtime.model primitives)}
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : CertiLean.Source.Model.ArrayOp) (identifier : Clight.Ident)
        (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions → fundef = callee op)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.withArrayCalls.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (changes : definesOps (fun op => !readOp op) program = false) :
    TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime projectionIds
      P primitives directContext caller R := by
  have reads := ReadTie.tableCallsRefineAt_of_reads (projectionIds := projectionIds)
    (directContext := directContext) (caller := caller) keeps includes defines closed changes
  have same : (fun allocation state memory =>
      good allocation state memory ∧ ReadTie (StringsDefined program) allocation state memory) =
        good := by
    funext allocation state memory
    exact propext ⟨And.left, fun held => ⟨held, gives held⟩⟩
  rwa [same] at reads

end CertiLean.Tactic.Certify.ArrayCall

namespace CertiLean.EndToEnd.Closing.Input

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Tactic.Header

/-- **The primitive calls of a module refine under the counts and every tie with the laws of the
tables**, at every ghost of the route: the calls of the modeled externs, the Nat arithmetic of
`lean.h` included, over `input.contractModuleFunctionsNat members links selection false intIds
natSelected`, with the premises of `CalleeEntryReady.countedNatArithPrimitivesRefineAtAnd`. It is
that theorem at `AtGhost ghost good`, whose states are those of a call
(`ClightCallRunAt.of_related`). -/
theorem CalleeEntryReady.natArithPrimitivesRefineAtTable {input : Input}
    (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    (contracts : ContractLayer.IncludesOf Contract.layerRegistry runtime ghost)
    (natContracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : TableKeeps ghost entry good) :
    CallsRefineAt (WithCounts 0 good) input.program runtime projectionIds
      (members.map Input.declaration)
      (input.contractModuleFunctionsNat members links selection false intIds natSelected)
      Source.Model.prims.call :=
  CallsRefineWith.imp
    (ready.countedNatArithPrimitivesRefineAtAnd links linked isScalar sliced natSliced notExtern
      contracts natContracts (laws.natArithKeepsNext route.framed))
    fun _ _ _ _ _ _ _ run => ClightCallRunAt.of_related
      (fun _ _ _ _ held => ⟨held.1, laws.tie held.2, fun _ _ => held.2⟩)
      (fun _ _ _ relation held =>
        ⟨held.1, held.2.2 (fun _ _ => relation.heapAddressBelow) held.2.1.2⟩) run

end CertiLean.EndToEnd.Closing.Input
