/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.Frame
public import CertiLean.Simulation.Concrete.Body.GroundPersistent
public import CertiLean.Simulation.Concrete.Data.Runtime
public import CertiLean.Simulation.Concrete.Layers.Closure

/-!
# The read-only blocks across a Clight run

A frame theorem for the blocks without writable permission, the blocks of the `const` ground
statics in the initial memory.

* `Runtime.Interface.PreservesReadOnlyBlocks`: every external call of a runtime preserves the
  read-only blocks (`Memory.State.PreservesReadOnlyBlocks`). It holds for each rule of the closure,
  constructor, scalar-boxing, `lean_is_scalar`, scalar-setter and reference-count layers (the
  `Call.preservesReadOnlyBlocks` lemmas, with `IncrementMemory`, `FieldDrop`, `FieldDrops`,
  `ConstructorRelease`, `ClosureRelease`, `ArrayRelease`, `Cascade`, `ColdRelease`,
  `ConstructorFree` and
  `DecRefRuntimeLayer.Release`), so for each layer over a runtime that has it
  (`preservesReadOnlyBlocks_extend`) and for `DataRuntime` over such a runtime
  (`preservesReadOnlyBlocks_dataRuntime`).
* `ClightSemantics.State.memory`: the memory of a Clight state.
* `ClightSemantics.Step.preservesReadOnlyBlocks`, `ClightSemantics.Steps.preservesReadOnlyBlocks`:
  in `clightModel program runtime` with `Clight1FunctionEntry` over a runtime that has it, every
  step and every run preserves the read-only blocks: an assignment is a store, a function entry
  allocates fresh blocks and assigns to them, a return frees the local blocks, which are freeable,
  and every external call is a call of the runtime.
* `Global.BytesReadback.of_steps`: so a valid block without writable byte keeps the bytes it holds
  across every such run.
* `Global.initialMemory_hasPermission_writable_readonly`,
  `Program.Certificate.hasPermission_writable_of_const`: in the initial memory of a program, the
  block of a read-only global variable, and so of a `const` global definition of the translation
  unit of a certificate, has no writable byte (`Genv.init_mem` drops its permission to readable).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Every external call of `runtime` preserves the read-only blocks of its memory
(`Memory.State.PreservesReadOnlyBlocks`). -/
def Interface.PreservesReadOnlyBlocks (runtime : Interface) : Prop :=
  ∀ {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
    {trace : runtime.Trace} {result : Value} {finalMemory : Memory.State},
    runtime.externalCall external arguments memory trace result finalMemory →
      memory.PreservesReadOnlyBlocks finalMemory

/-- Adding rules that preserve the read-only blocks to a runtime that preserves them gives a
runtime that preserves them. -/
theorem Interface.PreservesReadOnlyBlocks.externalUnion {runtime : Interface}
    (preserves : runtime.PreservesReadOnlyBlocks)
    {added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop}
    (addedPreserves :
      ∀ {external arguments memory trace result finalMemory},
        added external arguments memory trace result finalMemory →
          memory.PreservesReadOnlyBlocks finalMemory) :
    (externalUnion runtime added).PreservesReadOnlyBlocks := by
  intro _ _ _ _ _ _ call
  rcases call with call | call
  · exact preserves call
  · exact addedPreserves call

/-- Each closure call preserves the read-only blocks: the allocation preserves every existing
block and the setter is a store. -/
theorem ClosureRuntimeLayer.Call.preservesReadOnlyBlocks {base : Interface}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call : ClosureRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    memory.PreservesReadOnlyBlocks finalMemory := by
  cases call with
  | allocation _ _ _ _ _ _ _ transition =>
      exact (closureAllocationMemory_preservesExistingBlocks transition).preservesReadOnlyBlocks
  | setter _ _ _ _ _ _ _ _ _ store => exact Memory.State.preservesReadOnlyBlocks_store store

/-- The closure layer over a runtime that preserves the read-only blocks preserves them. -/
theorem ClosureRuntimeLayer.preservesReadOnlyBlocks_extend {base : Interface}
    (preserves : base.PreservesReadOnlyBlocks) :
    (ClosureRuntimeLayer.extend base).PreservesReadOnlyBlocks :=
  preserves.externalUnion ClosureRuntimeLayer.Call.preservesReadOnlyBlocks

/-- Each constructor call preserves the read-only blocks: the allocation preserves every
existing block and the setter is an assignment. -/
theorem ConstructorRuntimeLayer.Call.preservesReadOnlyBlocks {base : Interface}
    {program : CheckedProgram} {ids : EmitC.ProjectionHeaderClight.Identifiers}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call :
      ConstructorRuntimeLayer.Call base program ids external arguments memory trace result
        finalMemory) :
    memory.PreservesReadOnlyBlocks finalMemory := by
  cases call with
  | allocation _ _ _ _ _ _ _ transition =>
      exact (ConstructorAllocationMemory.preservesExistingBlocks transition).preservesReadOnlyBlocks
  | setter _ _ _ _ _ assignment =>
      exact Memory.State.preservesReadOnlyBlocks_assignLocation assignment

/-- The constructor layer over a runtime that preserves the read-only blocks preserves them. -/
theorem ConstructorRuntimeLayer.preservesReadOnlyBlocks_extend {base : Interface}
    (preserves : base.PreservesReadOnlyBlocks) (program : CheckedProgram)
    (ids : EmitC.ProjectionHeaderClight.Identifiers) :
    (ConstructorRuntimeLayer.extend base program ids).PreservesReadOnlyBlocks := by
  intro _ _ _ _ _ _ call
  rcases call with call | call
  · exact preserves call
  · exact call.preservesReadOnlyBlocks

/-- Each scalar-boxing call preserves the read-only blocks: `lean_box_uint32` leaves memory as
it is and an allocating box preserves every existing block. -/
theorem ScalarBoxingRuntimeLayer.Call.preservesReadOnlyBlocks {base : Interface}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call :
      ScalarBoxingRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    memory.PreservesReadOnlyBlocks finalMemory := by
  cases call with
  | uint32 _ _ _ _ finalMemory_eq =>
      subst finalMemory_eq
      exact Memory.State.PreservesReadOnlyBlocks.refl _
  | allocating _ _ _ _ transition =>
      exact (BoxedScalarAllocationMemory.preservesExistingBlocks transition).preservesReadOnlyBlocks

/-- The scalar-boxing layer over a runtime that preserves the read-only blocks preserves them. -/
theorem ScalarBoxingRuntimeLayer.preservesReadOnlyBlocks_extend {base : Interface}
    (preserves : base.PreservesReadOnlyBlocks) :
    (ScalarBoxingRuntimeLayer.extend base).PreservesReadOnlyBlocks :=
  preserves.externalUnion ScalarBoxingRuntimeLayer.Call.preservesReadOnlyBlocks

/-- Each `lean_is_scalar` call leaves memory as it is. -/
theorem IsScalarRuntimeLayer.Call.preservesReadOnlyBlocks {base : Interface}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call : IsScalarRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    memory.PreservesReadOnlyBlocks finalMemory := by
  cases call <;> exact Memory.State.PreservesReadOnlyBlocks.refl _

/-- The `lean_is_scalar` layer over a runtime that preserves the read-only blocks preserves
them. -/
theorem IsScalarRuntimeLayer.preservesReadOnlyBlocks_extend {base : Interface}
    (preserves : base.PreservesReadOnlyBlocks) :
    (IsScalarRuntimeLayer.extend base).PreservesReadOnlyBlocks :=
  preserves.externalUnion IsScalarRuntimeLayer.Call.preservesReadOnlyBlocks

/-- Each scalar-setter call is an assignment, so it preserves the read-only blocks. -/
theorem ScalarSetRuntimeLayer.Call.preservesReadOnlyBlocks {base : Interface}
    {program : CheckedProgram} {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call :
      ScalarSetRuntimeLayer.Call base program external arguments memory trace result
        finalMemory) :
    memory.PreservesReadOnlyBlocks finalMemory := by
  cases call with
  | scalar _ _ _ _ _ _ assignment =>
      exact Memory.State.preservesReadOnlyBlocks_assignLocation assignment
  | usize _ _ _ _ _ assignment =>
      exact Memory.State.preservesReadOnlyBlocks_assignLocation assignment
  | setTag _ _ _ _ _ assignment =>
      exact Memory.State.preservesReadOnlyBlocks_assignLocation assignment

/-- The scalar-setter layer over a runtime that preserves the read-only blocks preserves them. -/
theorem ScalarSetRuntimeLayer.preservesReadOnlyBlocks_extend {base : Interface}
    (preserves : base.PreservesReadOnlyBlocks) (program : CheckedProgram) :
    (ScalarSetRuntimeLayer.extend base program).PreservesReadOnlyBlocks := by
  intro _ _ _ _ _ _ call
  rcases call with call | call
  · exact preserves call
  · exact call.preservesReadOnlyBlocks

/-- An increment of a count is a store or leaves memory as it is. -/
theorem RefCountRuntimeLayer.IncrementMemory.preservesReadOnlyBlocks {memory finalMemory : Memory.State}
    {block : Block} {n : USize}
    (increment : RefCountRuntimeLayer.IncrementMemory memory block n finalMemory) :
    memory.PreservesReadOnlyBlocks finalMemory := by
  obtain ⟨_, _, stored | ⟨_, rfl⟩⟩ := increment
  · exact Memory.State.preservesReadOnlyBlocks_store stored
  · exact Memory.State.PreservesReadOnlyBlocks.refl _

/-- `dec` on one field word is a store or leaves memory as it is. -/
theorem RefCountRuntimeLayer.FieldDrop.preservesReadOnlyBlocks {memory later : Memory.State}
    {todo laterTodo : List Block} {field : Value}
    (drop : RefCountRuntimeLayer.FieldDrop memory todo field later laterTodo) :
    memory.PreservesReadOnlyBlocks later := by
  cases drop with
  | scalar _ => exact Memory.State.PreservesReadOnlyBlocks.refl _
  | shared _ _ store => exact Memory.State.preservesReadOnlyBlocks_store store
  | last _ => exact Memory.State.PreservesReadOnlyBlocks.refl _
  | neverFreed _ _ _ _ => exact Memory.State.PreservesReadOnlyBlocks.refl _
  | threaded _ _ _ _ _ store => exact Memory.State.preservesReadOnlyBlocks_store store
  | threadedLast _ => exact Memory.State.PreservesReadOnlyBlocks.refl _

/-- `dec` on the object fields of a constructor preserves the read-only blocks. -/
theorem RefCountRuntimeLayer.FieldDrops.preservesReadOnlyBlocks {block : Block}
    {index count : Nat} {memory later : Memory.State} {todo laterTodo : List Block}
    (drops : RefCountRuntimeLayer.FieldDrops block index count memory todo later laterTodo) :
    memory.PreservesReadOnlyBlocks later := by
  induction drops with
  | done => exact Memory.State.PreservesReadOnlyBlocks.refl _
  | next _ _ drop _ rest => exact drop.preservesReadOnlyBlocks.trans rest

/-- `lean_del_core` on a constructor drops its fields and frees its block, so it preserves the
read-only blocks. -/
theorem RefCountRuntimeLayer.ConstructorRelease.preservesReadOnlyBlocks {memory finalMemory : Memory.State}
    {block : Block} {todo laterTodo : List Block}
    (release : RefCountRuntimeLayer.ConstructorRelease memory block todo finalMemory laterTodo) :
    memory.PreservesReadOnlyBlocks finalMemory := by
  cases release with
  | intro _ _ _ _ drops freed =>
      obtain ⟨_, _, freeing⟩ := Memory.State.mallocFree_eq_some freed
      exact drops.preservesReadOnlyBlocks.trans (Memory.State.preservesReadOnlyBlocks_free freeing)

/-- `lean_del_core` on a closure drops its fixed arguments and frees its block, so it preserves
the read-only blocks. -/
theorem RefCountRuntimeLayer.ClosureRelease.preservesReadOnlyBlocks
    {memory finalMemory : Memory.State} {block : Block} {todo laterTodo : List Block}
    (release : RefCountRuntimeLayer.ClosureRelease memory block todo finalMemory laterTodo) :
    memory.PreservesReadOnlyBlocks finalMemory := by
  cases release with
  | intro _ _ _ drops freed =>
      obtain ⟨_, _, freeing⟩ := Memory.State.mallocFree_eq_some freed
      exact drops.preservesReadOnlyBlocks.trans (Memory.State.preservesReadOnlyBlocks_free freeing)

/-- `lean_del_core` on an array drops its elements and frees its block, so it preserves the
read-only blocks. -/
theorem RefCountRuntimeLayer.ArrayRelease.preservesReadOnlyBlocks
    {memory finalMemory : Memory.State} {block : Block} {todo laterTodo : List Block}
    (release : RefCountRuntimeLayer.ArrayRelease memory block todo finalMemory laterTodo) :
    memory.PreservesReadOnlyBlocks finalMemory := by
  cases release with
  | intro _ _ drops _ freed =>
      obtain ⟨_, _, freeing⟩ := Memory.State.mallocFree_eq_some freed
      exact drops.preservesReadOnlyBlocks.trans (Memory.State.preservesReadOnlyBlocks_free freeing)

/-- `lean_del_core` on a thunk or a reference drops its words and frees its block, so it preserves
the read-only blocks. -/
theorem RefCountRuntimeLayer.CellRelease.preservesReadOnlyBlocks
    {memory finalMemory : Memory.State} {block : Block} {todo laterTodo : List Block}
    (release : RefCountRuntimeLayer.CellRelease memory block todo finalMemory laterTodo) :
    memory.PreservesReadOnlyBlocks finalMemory := by
  have dropped : ∀ {words : List Nat} {memory later : Memory.State} {todo laterTodo : List Block},
      RefCountRuntimeLayer.NullableDrops block words memory todo later laterTodo →
        memory.PreservesReadOnlyBlocks later := by
    intro _ _ _ _ _ drops
    induction drops with
    | done => exact Memory.State.PreservesReadOnlyBlocks.refl _
    | null _ _ rest => exact rest
    | drop first _ rest => exact first.preservesReadOnlyBlocks.trans rest
  cases release with
  | intro _ _ drops freed =>
      obtain ⟨_, _, freeing⟩ := Memory.State.mallocFree_eq_some freed
      exact (dropped drops).trans (Memory.State.preservesReadOnlyBlocks_free freeing)

/-- The deletion loop of `lean_dec_ref_cold` preserves the read-only blocks. -/
theorem RefCountRuntimeLayer.Cascade.preservesReadOnlyBlocks {memory finalMemory : Memory.State}
    {todo : List Block} (cascade : RefCountRuntimeLayer.Cascade memory todo finalMemory) :
    memory.PreservesReadOnlyBlocks finalMemory := by
  induction cascade with
  | done => exact Memory.State.PreservesReadOnlyBlocks.refl _
  | next release _ rest => exact release.preservesReadOnlyBlocks.trans rest
  | mpz release _ rest =>
      cases release with
      | intro _ freed =>
          obtain ⟨_, _, freeing⟩ := Memory.State.mallocFree_eq_some freed
          exact (Memory.State.preservesReadOnlyBlocks_free freeing).trans rest
  | closure release _ rest => exact release.preservesReadOnlyBlocks.trans rest
  | scalar release _ rest =>
      cases release with
      | intro _ _ _ freed =>
          obtain ⟨_, _, freeing⟩ := Memory.State.mallocFree_eq_some freed
          exact (Memory.State.preservesReadOnlyBlocks_free freeing).trans rest
  | array release _ rest => exact release.preservesReadOnlyBlocks.trans rest
  | cell release _ rest => exact release.preservesReadOnlyBlocks.trans rest

/-- `lean_dec_ref_cold` preserves the read-only blocks. -/
theorem RefCountRuntimeLayer.ColdRelease.preservesReadOnlyBlocks {memory finalMemory : Memory.State}
    {block : Block} (release : RefCountRuntimeLayer.ColdRelease memory block finalMemory) :
    memory.PreservesReadOnlyBlocks finalMemory := by
  cases release with
  | retained _ _ => exact Memory.State.PreservesReadOnlyBlocks.refl _
  | counted _ _ _ store => exact Memory.State.preservesReadOnlyBlocks_store store
  | released _ _ cascade => exact cascade.preservesReadOnlyBlocks

/-- `lean_free_object` on a constructor frees its block, so it preserves the read-only blocks. -/
theorem RefCountRuntimeLayer.ConstructorFree.preservesReadOnlyBlocks {memory finalMemory : Memory.State}
    {block : Block} (free : RefCountRuntimeLayer.ConstructorFree memory block finalMemory) :
    memory.PreservesReadOnlyBlocks finalMemory := by
  cases free with
  | intro _ _ freed =>
      obtain ⟨_, _, freeing⟩ := Memory.State.mallocFree_eq_some freed
      exact Memory.State.preservesReadOnlyBlocks_free freeing

/-- `lean_dec_ref` preserves the read-only blocks. -/
theorem DecRefRuntimeLayer.Release.preservesReadOnlyBlocks {memory finalMemory : Memory.State}
    {block : Block} (release : DecRefRuntimeLayer.Release memory block finalMemory) :
    memory.PreservesReadOnlyBlocks finalMemory := by
  cases release with
  | decrement _ _ store => exact Memory.State.preservesReadOnlyBlocks_store store
  | cold _ _ _ release => exact release.preservesReadOnlyBlocks
  | persistent _ => exact Memory.State.PreservesReadOnlyBlocks.refl _

/-- The field loop of `lean_dec_ref_known` preserves the read-only blocks. -/
theorem RefCountRuntimeLayer.KnownDrops.preservesReadOnlyBlocks {block : Block}
    {index count : Nat} {memory finalMemory : Memory.State}
    (h : RefCountRuntimeLayer.KnownDrops block index count memory finalMemory) :
    memory.PreservesReadOnlyBlocks finalMemory := by
  induction h with
  | done => exact Memory.State.PreservesReadOnlyBlocks.refl _
  | scalar _ _ _ ih => exact ih
  | heap _ release _ ih => exact release.preservesReadOnlyBlocks.trans ih

/-- Each reference-count call preserves the read-only blocks. -/
theorem RefCountRuntimeLayer.Call.preservesReadOnlyBlocks {base : Interface}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call : RefCountRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    memory.PreservesReadOnlyBlocks finalMemory := by
  cases call with
  | taggedInc _ => exact Memory.State.PreservesReadOnlyBlocks.refl _
  | taggedIncN _ => exact Memory.State.PreservesReadOnlyBlocks.refl _
  | heapInc _ increment => exact increment.preservesReadOnlyBlocks
  | heapIncN _ increment => exact increment.preservesReadOnlyBlocks
  | decRefCold release => exact release.preservesReadOnlyBlocks
  | taggedDel _ => exact Memory.State.PreservesReadOnlyBlocks.refl _
  | heapDel free => exact free.preservesReadOnlyBlocks
  | taggedDec _ => exact Memory.State.PreservesReadOnlyBlocks.refl _
  | heapDec _ release => exact release.preservesReadOnlyBlocks
  | heapDecKnownShared _ _ release => exact release.preservesReadOnlyBlocks
  | heapDecKnownExclusive _ drops free =>
    exact drops.preservesReadOnlyBlocks.trans free.preservesReadOnlyBlocks

/-- The reference-count layer over a runtime that preserves the read-only blocks preserves
them. -/
theorem RefCountRuntimeLayer.preservesReadOnlyBlocks_extend {base : Interface}
    (preserves : base.PreservesReadOnlyBlocks) :
    (RefCountRuntimeLayer.extend base).PreservesReadOnlyBlocks := by
  intro _ _ _ _ _ _ call
  rcases call with call | call
  · exact preserves call
  · exact call.preservesReadOnlyBlocks

/-- The five data runtime layers over a runtime that preserves the read-only blocks preserve
them. -/
theorem preservesReadOnlyBlocks_dataRuntime {base : Interface}
    (preserves : base.PreservesReadOnlyBlocks) (program : CheckedProgram)
    (ids : EmitC.ProjectionHeaderClight.Identifiers) :
    (DataRuntime base program ids).PreservesReadOnlyBlocks :=
  RefCountRuntimeLayer.preservesReadOnlyBlocks_extend
    (ScalarSetRuntimeLayer.preservesReadOnlyBlocks_extend
      (IsScalarRuntimeLayer.preservesReadOnlyBlocks_extend
        (ScalarBoxingRuntimeLayer.preservesReadOnlyBlocks_extend
          (ConstructorRuntimeLayer.preservesReadOnlyBlocks_extend preserves program ids)))
      program)

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.CompCert.V318.ClightSemantics

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The memory of a Clight state. -/
def State.memory {model : Model} : State model → model.Memory
  | .executing _ _ _ _ _ memory => memory
  | .calling _ _ _ memory => memory
  | .returning _ _ memory => memory

/-- **Every Clight step over a runtime that preserves the read-only blocks preserves them**, in
`clightModel program runtime` with `Clight1FunctionEntry`: an assignment is a store or a byte
store, a function entry allocates fresh blocks and assigns to them, a return frees the local
blocks, an external call is a call of the runtime, and the other steps keep the memory. -/
theorem Step.preservesReadOnlyBlocks {program : CheckedProgram} {runtime : Runtime.Interface}
    (preserves : runtime.PreservesReadOnlyBlocks)
    {source target : State (clightModel program runtime)}
    {trace : (clightModel program runtime).Trace}
    (step :
      Step (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime) source trace
        target) :
    Memory.State.PreservesReadOnlyBlocks source.memory target.memory := by
  cases step with
  | assign _ _ _ assignment =>
      exact Memory.State.preservesReadOnlyBlocks_assignLocation assignment
  | builtin _ external => exact preserves external
  | returnNone freed => exact Memory.State.preservesReadOnlyBlocks_freeList freed
  | returnSome _ _ freed => exact Memory.State.preservesReadOnlyBlocks_freeList freed
  | skipCall _ freed => exact Memory.State.preservesReadOnlyBlocks_freeList freed
  | internalFunction entry =>
      obtain ⟨allocatedMemory, -, allocation, parameters, -⟩ := entry
      exact (Memory.State.PreservesExistingBlocks.ofAllocateVariables program runtime
        allocation).preservesReadOnlyBlocks.trans
          (parameters.preservesMemoryInvariantWithLookup
            (fun memory => Memory.State.PreservesReadOnlyBlocks allocatedMemory memory)
            (fun _ assignment preserved =>
              preserved.trans (Memory.State.preservesReadOnlyBlocks_assignLocation assignment))
            (Memory.State.PreservesReadOnlyBlocks.refl allocatedMemory))
  | externalFunction external => exact preserves external
  | _ => exact Memory.State.PreservesReadOnlyBlocks.refl _

/-- **Every Clight run over a runtime that preserves the read-only blocks preserves them**
(`Step.preservesReadOnlyBlocks` at each step). -/
theorem Steps.preservesReadOnlyBlocks {program : CheckedProgram} {runtime : Runtime.Interface}
    (preserves : runtime.PreservesReadOnlyBlocks)
    {source target : State (clightModel program runtime)}
    {traces : List (clightModel program runtime).Trace}
    (steps :
      Steps (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime) source
        traces target) :
    Memory.State.PreservesReadOnlyBlocks source.memory target.memory := by
  induction steps with
  | refl => exact Memory.State.PreservesReadOnlyBlocks.refl _
  | cons step _ rest => exact (step.preservesReadOnlyBlocks preserves).trans rest

end CertiLean.CompCert.V318.ClightSemantics

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Memory

/-- A memory that preserves the read-only blocks of `earlier` keeps the bytes of a valid block
of `earlier` without writable byte. -/
theorem BytesReadback.of_preservesReadOnlyBlocks {earlier later : State} {block : Block}
    {bytes : List UInt8} (readback : BytesReadback earlier block bytes)
    (valid : earlier.validBlock block)
    (notWritable : ∀ offset, earlier.hasPermission .current block offset .writable = false)
    (preservation : earlier.PreservesReadOnlyBlocks later) :
    BytesReadback later block bytes := by
  unfold BytesReadback at readback ⊢
  rw [← (preservation.agrees block valid notWritable).loadBytes]
  exact readback

/-- **A valid block without writable byte keeps its bytes across every Clight run** of
`clightModel program runtime` over a runtime that preserves the read-only blocks
(`ClightSemantics.Steps.preservesReadOnlyBlocks`). -/
theorem BytesReadback.of_steps {program : CheckedProgram} {runtime : Runtime.Interface}
    (preserves : runtime.PreservesReadOnlyBlocks)
    {source target : ClightSemantics.State (clightModel program runtime)}
    {traces : List (clightModel program runtime).Trace}
    (steps :
      ClightSemantics.Steps (clightModel program runtime)
        (Laws.Clight1FunctionEntry program runtime) source traces target)
    {block : Block} {bytes : List UInt8} (readback : BytesReadback source.memory block bytes)
    (valid : State.validBlock source.memory block)
    (notWritable :
      ∀ offset, State.hasPermission source.memory .current block offset .writable = false) :
    BytesReadback target.memory block bytes :=
  readback.of_preservesReadOnlyBlocks valid notWritable (steps.preservesReadOnlyBlocks preserves)

/-- Allocating a read-only global variable leaves no writable byte in its block: the bytes of its
initializers have the permission `globalPermission`, readable or nonempty, and the other offsets
have none. -/
theorem hasPermission_writable_allocateGlobal_readonly {environment : Environment}
    {memory allocated : State} {identifier : Clight.Ident}
    {globalVariable : Clight.GlobVar Clight.CType} (readonly_eq : globalVariable.readonly = true)
    (allocatedEq :
      allocateGlobal environment memory (identifier, .variable globalVariable) = some allocated)
    (offset : Int) :
    allocated.hasPermission .current memory.nextBlock offset .writable = false := by
  simp only [allocateGlobal] at allocatedEq
  generalize pairEq : memory.allocate 0 (initDataListSize globalVariable.initializers) =
    pair at allocatedEq
  obtain ⟨fresh, freshBlock⟩ := pair
  have blockEq : freshBlock = memory.nextBlock := by
    simp only [State.allocate, Prod.mk.injEq] at pairEq
    exact pairEq.2.symm
  simp only at allocatedEq
  split at allocatedEq
  · contradiction
  rename_i zeroed zeroedEq
  split at allocatedEq
  · contradiction
  rename_i initialized initializedEq
  rw [hasPermission_dropPermission allocatedEq]
  subst blockEq
  by_cases inRange : memory.nextBlock = memory.nextBlock ∧ 0 ≤ offset ∧
      offset < initDataListSize globalVariable.initializers
  · rw [ite_eq_left inRange]
    unfold globalPermission
    split
    · rfl
    · first
        | rfl
        | (simp only [readonly_eq, ↓reduceIte]; rfl)
  rw [ite_eq_right inRange, hasPermission_eq_of_rangePermission_eq
      (storeInitDataList_rangePermission initializedEq .current memory.nextBlock offset
        (offset + 1) .writable),
    hasPermission_eq_of_rangePermission_eq
      (storeZeros_rangePermission zeroedEq .current memory.nextBlock offset (offset + 1)
        .writable),
    hasPermission_allocate pairEq, ite_eq_left rfl, decide_eq_false_iff_not]
  exact fun range => inRange ⟨rfl, range⟩

/-- **The block of a read-only global variable of the initial memory has no writable byte**, in a
program with uniquely named definitions: the later globals preserve the block
(`allocateGlobals_mem_allocateGlobal`). -/
theorem initialMemory_hasPermission_writable_readonly {program : Clight.ProgramInput}
    {memory : State} {identifier : Clight.Ident} {globalVariable : Clight.GlobVar Clight.CType}
    (readonly_eq : globalVariable.readonly = true)
    (namesNodup : (program.definitions.map Prod.fst).Nodup)
    (member : (identifier, .variable globalVariable) ∈ program.definitions)
    (initial : initialMemory program = some memory) :
    ∃ block,
      (ofProgram program).findSymbol identifier = some block ∧ memory.validBlock block ∧
        ∀ offset, memory.hasPermission .current block offset .writable = false := by
  obtain ⟨before, after, allocation, symbol, valid, preservation⟩ :=
    allocateGlobals_mem_allocateGlobal
      (ofProgram program) (empty program.publicNames)
      Memory.empty memory program.definitions identifier
      (.variable globalVariable) rfl namesNodup member
      (by simpa only [initialMemory] using initial)
  have agreement := preservation.agrees before.nextBlock valid
  refine ⟨before.nextBlock, by simpa only [ofProgram, ofDefinitions] using symbol,
    preservation.validBlock valid, fun offset => ?_⟩
  rw [← agreement.hasPermission .current offset .writable]
  exact hasPermission_writable_allocateGlobal_readonly readonly_eq allocation offset

end CertiLean.CompCert.V318.Concrete.Global

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Global
open CertiLean.EmitC

/-- **The block of a `const` global of the translation unit of an LP64 certificate has no
writable byte in the initial memory**: the global lowers to a read-only global variable
(`ToClight.lowerGlobalDefinition_readonly`) of the assembled program
(`initialMemory_hasPermission_writable_readonly`). -/
theorem Certificate.hasPermission_writable_of_const
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output
        resolved runtime LP64ClightContext.context header main)
    {memory : Memory.State}
    (initialized : initialMemory certificate.program = some memory)
    {definition : Surface.GlobalDefinition}
    (itemMember : .globalDefinition definition ∈ certificate.surfaceUnit.items)
    (const_eq : definition.const = true) :
    ∃ identifier block,
      LP64ClightContext.context.identifier definition.name = some identifier ∧
        (ofProgram certificate.program).findSymbol identifier = some block ∧
        memory.validBlock block ∧
        ∀ offset, memory.hasPermission .current block offset .writable = false := by
  obtain ⟨lowered, lowering, loweredMember⟩ := certificate.surfaceLoweredGlobal_mem itemMember
  obtain ⟨identifier_eq, globalVariable, definition_eq, readonly_eq⟩ :=
    ToClight.lowerGlobalDefinition_readonly lowering
  have variableMember :
      (lowered.1, .variable globalVariable) ∈ certificate.clight.lowered.definitions := by
    rw [← definition_eq]
    exact loweredMember
  obtain ⟨_, defined, links⟩ := certificate.loweredDefinition_links variableMember
  obtain ⟨_, rfl, -, readonly, -⟩ := links.variable_eq
  obtain ⟨block, symbol, valid, notWritable⟩ :=
    initialMemory_hasPermission_writable_readonly ((readonly.trans readonly_eq).trans const_eq)
      certificate.definitionNamesNodup defined initialized
  exact ⟨lowered.1, block, identifier_eq, symbol, valid, notWritable⟩

end CertiLean.EmitC.Program
