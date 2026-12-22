/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.ArrayCallLet
import CertiLean.Tactic.Certify.ArrayClosing
import CertiLean.Runtime.Contract.CountedDrops
import CertiLean.Tactic.Certify.ContractArray
import CertiLean.Tactic.Header.NatArithCounted

/-!
# The read tie of the array route

The reads of the `Array` table (`keptOp`) read the fields and slots of an array object and the
bytes of a string object, never its `m_rc` word. The tie of the array route at the uncounted count
(`ReadTie`) holds exactly what they read, so it survives every count step of a body with checked
drops: increments, non-final decrements and releases.

* `RouteTieAt.eraseObject`: the tie of the array route at every count survives the erasure of a
  heap object in a memory that agrees at every other block; `RouteTieAt.keepsRelease`,
  `RouteTieAt.keepsReplaceStore` and `RouteTieAt.keepsPreserveTarget`: its laws at every count.
* `ReadTie strings`: `RouteTieAt` at the uncounted count. `ReadTie.withReferences`: it survives a
  change of the count of a heap object with a store of the `int32` at byte 0 of its block, or with
  no write; `ReadTie.keepsIncrementZero` and `ReadTie.keepsDecrement`: so it survives increments
  and non-final decrements with their count writes; `ReadTie.dropsKeeps`: it has the laws of the
  drops (`DropsKeeps`).
* `RouteTie.read`: the tie of the array route gives the read tie; `ReadTie.route`: the read tie
  and the counts (`CountsReady 0`) give the tie of the array route, since the count word of an
  object with the single-threaded count 1 is 1.
* `ReadTie.arrayCallsRefineAt`: in a program that defines only the reads of the table, its calls
  refine under the counts and every tie beside the read tie (`TableCallsRefineAt.of_kept`); with
  `ReadTie.dropsKeeps` and `DropsKeeps.and` these are the premises of `DropsKeeps.dropsCallRun` at
  a tie beside the read tie.
* `ReadTie.ugetOwnedExternal_callRunAt` and `ReadTie.getOwnedExternal_callRunAt`: the owned reads
  `Array.uget` and `Array.getInternal` under the counts, every tie `other` kept by increments and
  the read tie (`countedGetOwnedExternal_callRunAt`); `readOp`: the reads and these owned reads;
  `definesOps_readOp_of_keptOp`: a program that defines only the reads defines only `readOp`;
  `ReadTie.readCallee_callRunAt` and `ReadTie.tableCallsRefineAt_of_reads`: the calls of the table
  refine there in a program that defines no operation outside `readOp`.
* `ReadTie.moduleCallRunOn`: the members of a module with checked drops and `Array` calls refine
  under the counts, the tie of the headed ghost of a framed ghost and the read tie, when the calls
  of the modeled externs refine under that tie: the bodies of `DropsKeeps.dropsBodiesRefineOn`
  closed by the knot `arrayModuleKnotRunOn`.

All results hold for every program.
-/

namespace CertiLean.Tactic.Certify.ArrayCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- **The tie of the array route at every count survives the erasure of a heap object.** At a
source heap related to `memory`, the erasure of the object `o` at `a` keeps the tie at the counts
`count` in every memory `later` that agrees with `memory` at every block other than that of `a`
(`agree`): every other object keeps its block, apart from that of `a` by the injectivity of the
world below `next`. -/
theorem RouteTieAt.eraseObject
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount} {strings : Prop}
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject}
    (tied : RouteTieAt count strings allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (agree : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt later block) :
    RouteTieAt count strings allocation (state.eraseObject a) later := by
  have earlier :
      ∀ ⦃address : CertiLean.Runtime.Address⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
      (state.eraseObject a).heap address = some object →
        state.heap address = some object ∧
          memory.AgreesAt later (allocation.embedding address) := by
    intro address object found'
    by_cases same : address = a
    · subst same
      simp [CertiLean.Runtime.State.eraseObject] at found'
    · have before : state.heap address = some object := by
        simpa [CertiLean.Runtime.State.eraseObject,
          CertiLean.Runtime.Heap.erase_other _ _ _ same] using found'
      exact ⟨before, agree _ fun equal => same (allocation.embedding.injective_below
        (relation.heapAddressBelow before) (relation.heapAddressBelow found) equal)⟩
  obtain ⟨arrays, strs⟩ := tied
  refine ⟨fun address object size capacity elements found' payload => ?_,
    fun holds => ⟨fun address object size capacity length bytes found' payload => ?_,
      fun address object value closure found' payload => ?_⟩⟩
  · obtain ⟨before, agrees⟩ := earlier found'
    obtain ⟨values, block, related⟩ := arrays address object size capacity elements before payload
    exact ⟨values, block.ofAgreesAt agrees, related⟩
  · obtain ⟨before, agrees⟩ := earlier found'
    obtain ⟨text, encoded, held⟩ :=
      (strs holds).1 address object size capacity length bytes before payload
    exact ⟨text, encoded, StringCall.stringRep_holds_ofAgreesAt held agrees⟩
  · obtain ⟨before, agrees⟩ := earlier found'
    obtain ⟨word, loaded, related⟩ := (strs holds).2 address object value closure before payload
    exact ⟨word, by rw [← agrees.load]; exact loaded, related⟩

/-- The tie of the array route at every count is an entry premise kept by the erasure of a heap
object with a free of its block (`KeepsRelease`, `RouteTieAt.eraseObject`): the free keeps every
other block. -/
theorem RouteTieAt.keepsRelease
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount} (strings : Prop) :
    KeepsRelease (RouteTieAt count strings) :=
  fun relation lookup freed tied =>
    tied.eraseObject relation lookup fun _ different =>
      Memory.State.free_agreesAt_of_ne different freed

/-- The tie of the array route at every count is an entry premise kept by the replacement of a
heap object by a constructor object paired with a store into that object's block
(`KeepsReplaceStore`, `GatedRouteTieAt.replaceObject`): the replacement is neither an array nor a
string nor a forced thunk, and the store keeps every other block. -/
theorem RouteTieAt.keepsReplaceStore
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount} (strings : Prop) :
    KeepsReplaceStore (RouteTieAt count strings) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ relation lookup _ constructor _ storedEquation tied
  obtain ⟨_, _, _, replacementPayload⟩ := constructor
  rw [RouteTieAt.eq_gated] at tied ⊢
  exact tied.replaceObject relation lookup
    (fun _ different => Memory.State.store_agreesAt_of_ne different storedEquation)
    (fun _ _ _ payload => by rw [replacementPayload] at payload; cases payload)
    (fun _ _ _ _ _ payload => by rw [replacementPayload] at payload; cases payload)
    (fun _ _ _ _ payload => by rw [replacementPayload] at payload; cases payload)

/-- The tie of the array route at every count is an entry premise kept by target-only activity
that keeps every existing block, for a world that extends the earlier one
(`KeepsPreserveTarget`, `TieKeeps.preserve` of `RouteTieAt.keeps`). -/
theorem RouteTieAt.keepsPreserveTarget
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount} (strings : Prop) :
    KeepsPreserveTarget (RouteTieAt count strings) :=
  fun relation extension preserved tied =>
    (RouteTieAt.keeps strings _).preserve tied relation extension preserved

/-- **The read tie of the array route.** The tie of the array route at the uncounted count
(`RouteTieAt`): every array object of the source heap of `state` is an array object of `memory`
(`ArrayBlock`) at the block of its address in the world `allocation`, with its size and capacity
and slots related to its elements, and no claim on its `m_rc` word; and, when `strings` holds,
every string object is a string object of `memory` there (`StringCall.StringTie`) and every forced
thunk object holds a word related to its value at offset 8 there (`ThunkCall.ThunkTie`). -/
def ReadTie (strings : Prop) (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  RouteTieAt (fun _ => .uncounted) strings allocation state memory

/-- **The read tie survives a change of the count of a heap object.** At a source heap related to
`memory`, the replacement of the object `o` at `a` by `o` with the count `references` keeps the
read tie in the memory `later` that is a store of an `int32` at byte 0 of the block of `a` or
`memory` itself (`effect`): the store keeps every word from byte 4 on, every write and every other
block (`ArrayBlock.count`), and a string object of the memory after it
(`stringRep_holds_store_count`) and the word at offset 8 of a forced thunk. -/
theorem ReadTie.withReferences {strings : Prop} {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {references : CertiLean.Runtime.RefCount}
    (tied : ReadTie strings allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (effect :
      (∃ value, memory.store .int32 (allocation.embedding a) 0 value = some later) ∨
        later = memory) :
    ReadTie strings allocation (state.replaceObject a (o.withReferences references)) later := by
  have kept : ∀ (chunk : Clight.MemoryChunk) (offset : Int), 4 ≤ offset →
      later.load chunk (allocation.embedding a) offset =
        memory.load chunk (allocation.embedding a) offset := by
    intro chunk offset far
    rcases effect with ⟨_, stored⟩ | rfl
    · exact Memory.State.load_store_other_same_block stored
        (Or.inl (by simp [Memory.chunkSize]; omega))
    · rfl
  have writable : ∀ (chunk : Clight.MemoryChunk) (offset : Int),
      later.validAccess chunk (allocation.embedding a) offset .writable =
        memory.validAccess chunk (allocation.embedding a) offset .writable := by
    intro chunk offset
    rcases effect with ⟨_, stored⟩ | rfl
    · exact Memory.State.validAccess_store stored _ _ _ _
    · rfl
  rw [ReadTie, RouteTieAt.eq_gated]
  refine GatedRouteTieAt.replaceObject (RouteTieAt.eq_gated ▸ tied) relation found
    (fun block different => ?_) (fun size capacity elements payload => ?_)
    (fun holds size capacity length bytes payload => ?_) (fun holds _ value closure payload => ?_)
  · rcases effect with ⟨_, stored⟩ | rfl
    · exact Memory.State.store_agreesAt_of_ne different stored
    · exact Memory.State.AgreesAt.refl _ _
  · obtain ⟨values, block, related⟩ := tied.1 a o size capacity elements found payload
    exact ⟨values, block.count kept writable False.elim (fun single => by cases single), related⟩
  · obtain ⟨text, encoded, held⟩ := (tied.2 holds).1 a o size capacity length bytes found payload
    refine ⟨text, encoded, ?_⟩
    rcases effect with ⟨_, stored⟩ | rfl
    · exact CertiLean.Source.Claim.stringRep_holds_store_count stored held
    · exact held
  · obtain ⟨word, loaded, related⟩ := (tied.2 holds).2 a o value closure found payload
    refine ⟨word, ?_, related⟩
    rcases effect with ⟨_, stored⟩ | rfl
    · rw [kept _ _ (by omega)]
      exact loaded
    · exact loaded

/-- The read tie is an entry premise kept by the pair of a source increment by
`n ≤ LEAN_RC_INC_MAX` and its target count write (`KeepsIncrementZero`): a checked increment of a
tagged value changes nothing, and the increment of a heap object writes its count word or nothing
(`ReadTie.withReferences`). -/
theorem ReadTie.keepsIncrementZero (strings : Prop) : KeepsIncrementZero (ReadTie strings) := by
  intro _ _ _ _ _ _ _ _ _ _ relation _ step effect tied
  cases step with
  | taggedChecked payload =>
      have memory_eq : _ = _ := effect
      subst memory_eq
      exact tied
  | heap lookup =>
      obtain ⟨_, _, stored | ⟨_, unchanged⟩⟩ := effect
      · exact tied.withReferences relation lookup (.inl ⟨_, stored⟩)
      · exact tied.withReferences relation lookup (.inr unchanged)

/-- The read tie is an entry premise kept by the pair of a non-final source decrement of a heap
object and its target count write (`KeepsDecrement`, `ReadTie.withReferences`). -/
theorem ReadTie.keepsDecrement (strings : Prop) : KeepsDecrement (ReadTie strings) := by
  intro _ _ _ _ _ _ _ _ _ _ relation step effect tied
  cases step with
  | heap lookup _ =>
      obtain ⟨_, _, _, _, stored⟩ := effect
      exact tied.withReferences relation lookup (.inl ⟨_, stored⟩)

/-- **The read tie has the laws of the drops** (`DropsKeeps`) at every premise `strings`:
`RouteTieAt.keeps`, `ReadTie.keepsIncrementZero`, `RouteTieAt.keepsReplaceStore`,
`ReadTie.keepsDecrement`, `RouteTieAt.keepsRelease` and `RouteTieAt.keepsPreserveTarget`. -/
theorem ReadTie.dropsKeeps (strings : Prop) (projectionIds : ProjectionHeaderClight.Identifiers) :
    DropsKeeps projectionIds (ReadTie strings) :=
  ⟨RouteTieAt.keeps strings projectionIds, ReadTie.keepsIncrementZero strings,
    RouteTieAt.keepsReplaceStore strings, ReadTie.keepsDecrement strings,
    RouteTieAt.keepsRelease strings, RouteTieAt.keepsPreserveTarget strings⟩

/-- **The tie of the array route gives the read tie**: an array object at the count of its header
is one at the uncounted count (`ArrayBlock.count`). -/
theorem RouteTie.read {strings : Prop} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State}
    (tied : RouteTie strings allocation state memory) : ReadTie strings allocation state memory :=
  ⟨fun address object size capacity elements found payload =>
      (tied.1 address object size capacity elements found payload).imp fun _ held =>
        ⟨held.1.count (fun _ _ _ => rfl) (fun _ _ => rfl) False.elim
          (fun single => by cases single),
          held.2⟩,
    tied.2⟩

/-- **The read tie and the counts give the tie of the array route**: at the counts of every heap
object (`CountsReady 0`), the count word of an object with the single-threaded count 1 encodes 1,
so it is the word 1 (`RefCount.Encodes`). -/
theorem ReadTie.route {strings : Prop} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State}
    (tied : ReadTie strings allocation state memory)
    (counts : CountsReady 0 allocation state memory) :
    RouteTie strings allocation state memory := by
  refine ⟨fun address object size capacity elements found payload => ?_, tied.2⟩
  obtain ⟨values, block, related⟩ := tied.1 address object size capacity elements found payload
  refine ⟨values, block.count (fun _ _ _ => rfl) (fun _ _ => rfl) False.elim fun single => ?_,
    related⟩
  obtain ⟨⟨rc, read, encodes⟩, -⟩ := counts address object found
  have one : object.header.references = .singleThreaded 1 := single
  rw [one] at encodes
  obtain rfl : rc = 1 := Int32.toInt_inj.mp (encodes.2.trans (by decide))
  have one_eq : (1 : Int32).toUInt32 = Word32.one := by decide
  unfold DecRef.CountAt at read
  rw [one_eq] at read
  exact read

/-- **The read tie survives an increment written in a later memory.** At a source heap related to
`memory`, the source increment of the object at `address` (`step`) keeps the read tie from
`memory` to every memory `laterMemory` reached by a memory `bodyMemory` that keeps the existing
blocks of `memory` (`preserved`), the count write of the increment at the block of `address` there
(`effect`, `RefCountRuntimeLayer.IncrementMemory`), and a memory that agrees with the result at
every block valid in `memory` (`agrees`), in every world that extends `allocation`: every heap
object keeps its block below the source frontier, the block of `address` keeps its words from byte
4 on and its writes (`ArrayBlock.count`, `stringRep_holds_store_count`), and every other block is
kept by the injectivity of the world below `next`. -/
theorem ReadTie.keepsRetained {strings : Prop} {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state finalState : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address}
    {count : Nat} {check : Bool} {n : USize}
    {memory bodyMemory callMemory laterMemory : Memory.State}
    (step : CertiLean.Runtime.Increment (.heap address) count check false state finalState)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tied : ReadTie strings allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (preserved : memory.PreservesExistingBlocks bodyMemory)
    (effect : RefCountRuntimeLayer.IncrementMemory bodyMemory (allocation.embedding address) n
      callMemory)
    (agrees : ∀ block, memory.validBlock block → callMemory.AgreesAt laterMemory block) :
    ReadTie strings laterAllocation finalState laterMemory := by
  cases step with
  | heap lookup =>
  obtain ⟨_, _, effect⟩ := effect
  have kept : ∀ (chunk : Clight.MemoryChunk) (offset : Int), 4 ≤ offset →
      callMemory.load chunk (allocation.embedding address) offset =
        bodyMemory.load chunk (allocation.embedding address) offset := by
    intro chunk offset far
    rcases effect with stored | ⟨-, rfl⟩
    · exact Memory.State.load_store_other_same_block stored
        (Or.inl (by simp [Memory.chunkSize]; omega))
    · rfl
  have writable : ∀ (chunk : Clight.MemoryChunk) (offset : Int),
      callMemory.validAccess chunk (allocation.embedding address) offset .writable =
        bodyMemory.validAccess chunk (allocation.embedding address) offset .writable := by
    intro chunk offset
    rcases effect with stored | ⟨-, rfl⟩
    · exact Memory.State.validAccess_store stored _ _ _ _
    · rfl
  have moved : ∀ ⦃a : CertiLean.Runtime.Address⦄ ⦃o : CertiLean.Runtime.HeapObject⦄,
      state.heap a = some o → laterAllocation.embedding a = allocation.embedding a :=
    fun _ _ found => extension.toBlock_eq (relation.heapAddressBelow found)
  have other : ∀ ⦃replacement : CertiLean.Runtime.HeapObject⦄ ⦃a : CertiLean.Runtime.Address⦄
      ⦃o : CertiLean.Runtime.HeapObject⦄,
      (state.replaceObject address replacement).heap a = some o → a ≠ address →
        state.heap a = some o ∧ memory.AgreesAt laterMemory (allocation.embedding a) := by
    intro _ a o found here
    have before : state.heap a = some o := by
      dsimp only [CertiLean.Runtime.State.replaceObject] at found
      rwa [CertiLean.Runtime.Heap.insert_other _ _ _ _ here] at found
    have apart : allocation.embedding a ≠ allocation.embedding address := fun same =>
      here (allocation.embedding.injective_below (relation.heapAddressBelow before)
        (relation.heapAddressBelow lookup) same)
    have valid := relation.heapBlockValid before
    refine ⟨before, ((preserved.agrees _ valid).trans ?_).trans (agrees _ valid)⟩
    rcases effect with stored | ⟨-, rfl⟩
    · exact Memory.State.store_agreesAt_of_ne apart stored
    · exact Memory.State.AgreesAt.refl _ _
  have self : ∀ ⦃replacement o : CertiLean.Runtime.HeapObject⦄,
      (state.replaceObject address replacement).heap address = some o → o = replacement := by
    intro _ o found
    dsimp only [CertiLean.Runtime.State.replaceObject] at found
    rw [CertiLean.Runtime.Heap.insert_self] at found
    exact (Option.some.inj found).symm
  have valid := relation.heapBlockValid lookup
  obtain ⟨arrays, strs⟩ := tied
  refine ⟨fun a o size capacity elements found payload => ?_,
    fun holds => ⟨fun a o size capacity length bytes found payload => ?_,
      fun a o value closure found payload => ?_⟩⟩
  · by_cases here : a = address
    · subst here
      cases self found
      obtain ⟨values, block, related⟩ := arrays a _ size capacity elements lookup payload
      refine ⟨values, ?_, fun i he hv => (related i he hv).transport extension⟩
      rw [moved lookup]
      exact ((block.ofAgreesAt (preserved.agrees _ valid)).count kept writable False.elim
        (fun single => by cases single)).ofAgreesAt (agrees _ valid)
    · obtain ⟨before, agreement⟩ := other found here
      obtain ⟨values, block, related⟩ := arrays a o size capacity elements before payload
      refine ⟨values, ?_, fun i he hv => (related i he hv).transport extension⟩
      rw [moved before]
      exact block.ofAgreesAt agreement
  · by_cases here : a = address
    · subst here
      cases self found
      obtain ⟨text, encoded, held⟩ :=
        (strs holds).1 a _ size capacity length bytes lookup payload
      refine ⟨text, encoded, ?_⟩
      rw [moved lookup]
      have body := StringCall.stringRep_holds_ofAgreesAt held (preserved.agrees _ valid)
      refine StringCall.stringRep_holds_ofAgreesAt ?_ (agrees _ valid)
      rcases effect with stored | ⟨-, rfl⟩
      · exact CertiLean.Source.Claim.stringRep_holds_store_count stored body
      · exact body
    · obtain ⟨before, agreement⟩ := other found here
      obtain ⟨text, encoded, held⟩ :=
        (strs holds).1 a o size capacity length bytes before payload
      refine ⟨text, encoded, ?_⟩
      rw [moved before]
      exact StringCall.stringRep_holds_ofAgreesAt held agreement
  · by_cases here : a = address
    · subst here
      cases self found
      obtain ⟨word, loaded, related⟩ := (strs holds).2 a _ value closure lookup payload
      refine ⟨word, ?_, related.transport extension⟩
      rw [moved lookup, ← (agrees _ valid).load]
      rcases effect with stored | ⟨-, rfl⟩
      · rw [Memory.State.load_store_other_same_block stored
          (Or.inl (by simp [Memory.chunkSize] <;> omega)), ← (preserved.agrees _ valid).load]
        exact loaded
      · rw [← (preserved.agrees _ valid).load]
        exact loaded
    · obtain ⟨before, agreement⟩ := other found here
      obtain ⟨word, loaded, related⟩ := (strs holds).2 a o value closure before payload
      refine ⟨word, ?_, related.transport extension⟩
      rw [moved before, ← agreement.load]
      exact loaded

/-- **The read tie has the laws of the counted Nat arithmetic** (`NatArithRun.NatArithKeeps`) at
every premise `strings`: `RouteTieAt.keepsPreserveTarget`, `RouteTieAt.allocateMPZ` and
`ReadTie.keepsRetained`. -/
theorem ReadTie.natArithKeeps (strings : Prop) :
    CertiLean.Tactic.Header.NatArithRun.NatArithKeeps (ReadTie strings) :=
  ⟨RouteTieAt.keepsPreserveTarget strings,
    fun n _ _ _ _ _ _ _ tied relation preserved extension =>
      RouteTieAt.allocateMPZ n tied relation preserved extension,
    fun _ _ _ _ _ _ _ _ _ _ _ step relation tied extension preserved effect agrees =>
      ReadTie.keepsRetained step relation tied extension preserved effect agrees⟩

end CertiLean.Tactic.Certify.ArrayCall

namespace CertiLean.Tactic.Certify.ArrayCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Source.Claim (ArrayFields)
open CertiLean.Source.Model (ArrayOp)
open Lean.Compiler.LCNF (Decl)

/-- **The external call step of `Array.uget` under the counts and the read tie.** For every tie
`other` kept by increments, `lean_array_uget` on the array and the `USize` index `w`,
`w.toNat < n`, has an `ExternalCallRunAt` under the counts, `other` and the read tie
(`countedGetOwnedExternal_callRunAt`, `ReadTie.keepsIncrementZero`). -/
theorem ReadTie.ugetOwnedExternal_callRunAt
    {other : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (otherKeeps : KeepsIncrementZero other) (strings : Prop)
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf [Contract.arrayUgetEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value} {a} {o}
    {n c : Nat} {elements : List CertiLean.Runtime.Value} (found : state.heap a = some o)
    (payload : o.payload = .array n c elements) {w : UInt64} (below : w.toNat < n)
    (got : elements[w.toNat]? = some result)
    (increment : CertiLean.Runtime.Increment result 1 true false state finalState)
    (typed : resultTyped result) :
    ExternalCallRunAt
      (WithCounts 0 fun allocation state memory =>
        other allocation state memory ∧ ReadTie strings allocation state memory)
      program runtime projectionIds Contract.arrayUgetEntry.external parameterTypes resultTyped
      [.heap a, .scalar (.usize w)] state finalState result :=
  countedGetOwnedExternal_callRunAt (fun tied => tied.2.1)
    (fun relation small step effect tied =>
      ⟨otherKeeps relation small step effect tied.1,
        ReadTie.keepsIncrementZero strings relation small step effect tied.2⟩)
    includes found payload below got increment (.scalar (.usize w))
    (.long (UInt64.ofNat w.toNat))
    (fun _ _ related => by
      obtain ⟨representation, -⟩ := related
      cases representation
      simp)
    (fun _ _ _ _ fields loaded incremented =>
      ⟨_, n, c, w.toNat, rfl, fields, below, loaded, incremented⟩) typed

/-- **The external call step of `Array.getInternal` under the counts and the read tie.** The same
for `lean_array_fget` on the array and the boxed index (`countedGetOwnedExternal_callRunAt`). -/
theorem ReadTie.getOwnedExternal_callRunAt
    {other : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (otherKeeps : KeepsIncrementZero other) (strings : Prop)
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf [Contract.arrayFgetEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value} {a} {o}
    {n c : Nat} {elements : List CertiLean.Runtime.Value} (found : state.heap a = some o)
    (payload : o.payload = .array n c elements) {i : Nat} (below : i < n)
    (got : elements[i]? = some result)
    (increment : CertiLean.Runtime.Increment result 1 true false state finalState)
    (typed : resultTyped result) :
    ExternalCallRunAt
      (WithCounts 0 fun allocation state memory =>
        other allocation state memory ∧ ReadTie strings allocation state memory)
      program runtime projectionIds Contract.arrayFgetEntry.external parameterTypes resultTyped
      [.heap a, .tagged i] state finalState result :=
  countedGetOwnedExternal_callRunAt (fun tied => tied.2.1)
    (fun relation small step effect tied =>
      ⟨otherKeeps relation small step effect tied.1,
        ReadTie.keepsIncrementZero strings relation small step effect tied.2⟩)
    includes found payload below got increment (.tagged i)
    (.long (taggedWord i))
    (fun _ _ related => by obtain ⟨representation, -⟩ := related; cases representation; rfl)
    (fun _ _ _ _ fields loaded incremented =>
      ⟨_, n, c, i, rfl, fields, below, loaded, incremented⟩) typed

/-- The reads of the table under the counts: the reads that keep the state (`keptOp`) and the
owned reads `getInternal` and `uget`. -/
def readOp (op : ArrayOp) : Bool := keptOp op || op matches .getInternal | .uget

/-- **A program that defines only the reads of the table defines only the reads under the
counts.** `definesOps` finds no operation outside `keptOp` only if it finds none outside
`readOp`, since `readOp` holds wherever `keptOp` holds. -/
theorem definesOps_readOp_of_keptOp {program : CheckedProgram}
    (changes : definesOps (fun op => !keptOp op) program = false) :
    definesOps (fun op => !readOp op) program = false := by
  cases h : definesOps (fun op => !readOp op) program
  · rfl
  · obtain ⟨op, notRead, identifier, fundef, named, member⟩ :=
      (definesOps_iff (ops := fun op => !readOp op)).mpr h
    have notKept : keptOp op = false := by
      revert notRead
      cases k : keptOp op <;> simp [readOp, k]
    exact absurd (changes.symm.trans ((definesOps_iff (ops := fun op => !keptOp op)).mp
      ⟨op, by simp [notKept], identifier, fundef, named, member⟩)) Bool.false_ne_true

/-- **The call step of every read of the table under the counts and the read tie.** The reads that
keep the state (`keptOp`, `keptCallee_callRunAt` at `ReadTie.route`) and the owned reads
`getInternal` and `uget` (`ReadTie.getOwnedExternal_callRunAt`,
`ReadTie.ugetOwnedExternal_callRunAt`) have a `FundefCallRunAt` of their callee under the counts,
every tie `other` kept by increments and the read tie. -/
theorem ReadTie.readCallee_callRunAt
    {other : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (otherKeeps : KeepsIncrementZero other) {strings : Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost) (op : ArrayOp)
    (read : readOp op = true)
    (used : stringOp op = true → strings)
    {resultTyped : CertiLean.Runtime.Value → Prop} {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step op values state finalState result)
    (typed : resultTyped result) :
    FundefCallRunAt
      (WithCounts 0 fun allocation state memory =>
        other allocation state memory ∧ ReadTie strings allocation state memory)
      program runtime projectionIds (callee op) (calleeParameters op) resultTyped
      (presentBy op.dropped values) state finalState result := by
  by_cases kept : keptOp op = true
  · exact keptCallee_callRunAt includes op kept (fun tied => (tied.2.2.route tied.1).1)
      (fun string => fun tied => (tied.2.2.2 (used string)).1) step typed
  have fget := includes.one Contract.arrayFgetEntry (by simp [arrayEntries])
  have uget := includes.one Contract.arrayUgetEntry (by simp [arrayEntries])
  cases op <;> first | exact absurd rfl kept | exact absurd read (by decide) | skip
  case getInternal =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl, found, payload, below, got, -, increment⟩ := step
    exact (ReadTie.getOwnedExternal_callRunAt otherKeeps strings fget found payload below got
      increment typed).fundefCallRunAt _ _
  case uget =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl, found, payload, below, got, -, increment⟩ := step
    exact (ReadTie.ugetOwnedExternal_callRunAt otherKeeps strings uget found payload below got
      increment typed).fundefCallRunAt _ _

/-- **The reads of the `Array` table refine under the counts and the read tie, owned reads
included.** In every program that defines no operation of the table other than the reads and the
owned reads `getInternal` and `uget` (`changes`), the calls of the table refine under the counts,
every tie `other` kept by increments and the read tie (`TableCallsRefineAt.of_runs` at
`ReadTie.readCallee_callRunAt`). -/
theorem ReadTie.tableCallsRefineAt_of_reads
    {other : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (otherKeeps : KeepsIncrementZero other)
    {program : CheckedProgram} {runtime : Runtime.Interface}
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
    (changes :
      definesOps (fun op => !readOp op) program = false) :
    TableCallsRefineAt Source.Model.ArrayOp.table
      (WithCounts 0 fun allocation state memory =>
        other allocation state memory ∧ ReadTie (StringsDefined program) allocation state memory)
      program runtime projectionIds P primitives directContext caller R :=
  TableCallsRefineAt.of_runs (q := primitives) callee calleeParameters callee_typed
    (fun _ _ _ _ _ step => Source.Model.ArrayOp.Step.reads step) (fun _ _ _ _ _ => id) defines
    closed fun op identifier fundef named member =>
      ReadTie.readCallee_callRunAt otherKeeps includes op (by
          cases same : readOp op
          · exact absurd (changes.symm.trans ((definesOps_iff
              (ops := fun op => !readOp op)).mp
              ⟨op, by simp [same], identifier, fundef, named, member⟩)) Bool.false_ne_true
          · rfl)
        (fun string => ⟨op, string, identifier, fundef, named, member⟩)

end CertiLean.Tactic.Certify.ArrayCall

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall

/-- **The reads of the `Array` table refine under the counts and the read tie beside every tie.**
In every program whose definitions at the identifier of the C name of an operation `op` of the
table are `callee op` (`defines`) and that defines no operation of the table other than the reads
(`changes`), at every runtime that includes the contracts of `arrayEntries` (`includes`), the calls
of the table refine (`TableCallsRefineAt`) under the counts (`WithCounts 0`) and every tie `other`
beside the read tie at `StringsDefined program`, at every call relation within the closed calls of
`P` over `primitives` with the `Array` calls (`closed`): `TableCallsRefineAt.of_kept`, whose array
tie is `ReadTie.route` and whose string tie is the one of the read tie. With
`ReadTie.dropsKeeps` and `DropsKeeps.and` it is the premise `arrays` of
`DropsKeeps.dropsCallRun`. -/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.ReadTie.arrayCallsRefineAt
    {other : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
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
    (changes : definesOps (fun op => !keptOp op) program = false) :
    TableCallsRefineAt Source.Model.ArrayOp.table
      (WithCounts 0 fun allocation state memory =>
        other allocation state memory ∧ ReadTie (StringsDefined program) allocation state memory)
      program runtime projectionIds P primitives directContext caller R :=
  TableCallsRefineAt.of_kept includes defines closed changes
    (fun tied => (tied.2.2.route tied.1).1) fun defined => fun tied => (tied.2.2.2 defined).1

/--
**The members of a module with checked drops and `Array` calls refine under the read tie.**

For a framed ghost `ghost` (`framed`) and an entry world `entry`, a checked program assembled from
`certified` (`checkedProgramInput`) whose definitions at the identifiers of the C names of the
operations of the table are their callees (`defines`) and that defines no operation of the table
other than the reads and the owned reads `getInternal` and `uget` (`changes`, `readOp`), a runtime
that includes the contracts of `arrayEntries` at a ghost `tables` (`includes`), a module `P` each of
whose declarations has a generated callee emitted in the context of `resolved`, whose lowered
function `functions` maps its name to, with a body certified at `counted = true` and at `drops` over
the source primitives with the partial applications at the arities of `P` (`callees`), that passes
`ContractLine.checkCountedWith drops excluded checked` (`lines`) and whose `let`s evaluate to big
numbers at the destinations that they drop or that `ids code` names there (`bigLets`, `BigLet`;
`BigLet.of_bigLetValueArray`), a precondition `pre` with `DropsPre P ids pre` (`dropsPre`), a module
without `del` (`free`) that declares no name of a modeled extern (`notExtern`), calls of the modeled
externs that refine under the joint tie (`primitiveRuns`) and a function map that maps no name of an
operation of the table (`notArray`): every declaration of `P` with the body `code` whose name
`functions` maps to `function` refines its body at the source model with the `Array` calls from the
calls of `pre`, under the counts, the tie of the headed ghost of `ghost` and the read tie at
`StringsDefined program`. The laws of the drops are `DropsKeeps.and` of `MpzGhost.Framed.dropsKeeps`
and `ReadTie.dropsKeeps`, the bodies are `DropsKeeps.dropsBodiesRefineOn` with the calls of the
table of `ReadTie.tableCallsRefineAt_of_reads` (the headed ghost is kept by increments,
`MpzGhost.Framed.keepsIncrementZero`), and the knot is `arrayModuleKnotRunOn`. It holds for every
program.
-/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.ReadTie.moduleCallRunOn
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    (framed : ghost.Framed) {entry : BlockAllocation} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    {drops : Bool}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee
          true [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {tables : MpzGhost} (includes : ContractLayer.IncludesOf arrayEntries runtime tables)
    (defines :
      ∀ (op : CertiLean.Source.Model.ArrayOp) (identifier : Clight.Ident)
        (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions → fundef = callee op)
    (changes : definesOps (fun op => !readOp op) program = false)
    {ids : Code .impure → List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bigLets :
      ∀ R : Source.CallRel (CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).withArrayCalls.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ d ∈ P, ∀ code, d.value = .code code →
          ∀ declaration ∈ ContractLine.countedLets code,
            CertiLean.Runtime.BigLet
              { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P) with call := R }
              (countedDecIds code ++ ids code) declaration)
    (dropsPre : DropsPre P ids pre)
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    (primitiveRuns :
      CallsRefineAt
        (WithCounts 0 fun allocation state memory =>
          MpzTied ghost.headed entry allocation state memory ∧
            ReadTie (StringsDefined program) allocation state memory)
        program runtime projectionIds P functions Source.Model.prims.call)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (notArray : ∀ op : Source.Model.ArrayOp, functions op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped declaration.params.toList arguments →
      pre declaration.name arguments state →
      bindParams (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P))
          .empty entryState code (.returned result bodyState) →
      ClightCallRunAt
        (WithCounts 0 fun allocation state memory =>
          MpzTied ghost.headed entry allocation state memory ∧
            ReadTie (StringsDefined program) allocation state memory)
        program runtime projectionIds function (GeneratedValueType · declaration.type)
        (nonvoidEntries declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result :=
  CertiLean.EndToEnd.arrayModuleKnotRunOn primitiveRuns.on notExtern notArray
    (((framed.headed.dropsKeeps projectionIds entry).and
        (ReadTie.dropsKeeps _ projectionIds)).dropsBodiesRefineOn (ghost := ghost)
      (primitives := Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
      (fun tied => tied.1.2) checkedProgramInput callees lines
      (fun _ closed _ _ => ReadTie.tableCallsRefineAt_of_reads
        (framed.headed.keepsIncrementZero entry) includes defines closed changes)
      bigLets dropsPre (Source.Model.prims_keepsBig.withPartialApply _) free)
    (fun d member _ mapped => by
      obtain ⟨callee, rfl, _, functionLookup, _⟩ := callees d member
      cases Option.some.inj (functionLookup.symm.trans mapped)
      exact callee.parameters_length)
    member value mapped

end CertiLean.CompCert.V318.Concrete.Runtime
