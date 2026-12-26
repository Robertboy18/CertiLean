/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.HeadStores
import CertiLean.Simulation.Concrete.Heap.Header.Alloc
import CertiLean.Contract.MallocGhost
import CertiLean.Simulation.Concrete.HeapImage
import CertiLean.Simulation.Concrete.Heap.Header.Keeps
import CertiLean.Contract.Rows.Nat.Headers
import CertiLean.Simulation.Concrete.Heap.Header.Shape

section

/-!
# Tests: the scalar stores at the head of a body

`headStores z code` on the head of a reuse join point that stores two bytes into `z` and then a
byte into another local: the two stores into `z` are taken in order, the store into the other
local ends the list, and `headStores_sound` gives the code back from them.
-/

namespace CertiLeanTest.HeadStores

open Lean Compiler LCNF
open CertiLean.CompCert.V318.Concrete.Runtime

/-- `sset z[1, 0] := a; sset z[1, 1] := b; sset other[1, 0] := a; return z` at `UInt8`. -/
def code : Code .impure :=
  .sset ⟨`z⟩ 1 0 ⟨`a⟩ (.const ``UInt8 []) <|
    .sset ⟨`z⟩ 1 1 ⟨`b⟩ (.const ``UInt8 []) <|
      .sset ⟨`other⟩ 1 0 ⟨`a⟩ (.const ``UInt8 []) <| .return ⟨`z⟩

/-- The two stores into `z`, by word index, offset and stored local. -/
example :
    (headStores ⟨`z⟩ code).1.map (fun store => (store.1, store.2.1, store.2.2.1.name)) =
      [(1, 0, `a), (1, 1, `b)] := by
  decide +kernel

/-- The store into `other` ends the list: it is the head of the rest. -/
example :
    (match (headStores ⟨`z⟩ code).2 with
      | .sset x _ _ _ _ _ _ => x.name == `other
      | _ => false) = true := by
  decide +kernel

/-- No store into `other` heads `code`. -/
example : (headStores ⟨`other⟩ code).1.length = 0 := by
  decide +kernel

/-- `headStores_sound` at `code`: the stores and the rest give `code` back. -/
example :
    code = (headStores ⟨`z⟩ code).1.foldr
      (fun store code => .sset ⟨`z⟩ store.1 store.2.1 store.2.2.1 store.2.2.2 code)
      (headStores ⟨`z⟩ code).2 :=
  headStores_sound rfl

end CertiLeanTest.HeadStores

end

section

/-!
# The header tag of a heap of a big number and a string

The premises of `Heap/HeaderAlloc.lean` hold together, from every memory: from the empty heap,
the fresh big number of `Contract.digitsHeaded_allocates` gives the header relation of the heap
that holds it, by `EmbeddedHeaderHeapRelation.allocate` and by `EmbeddedHeaderHeapRelation.ofTies`
from the tie of the malloc ghost, and a fresh empty string of `stringAllocationMemory` after it
gives the relation of the heap that holds both (`EmbeddedHeaderHeapRelation.allocate`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

private theorem oneMpz_lookup {n : Nat} {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    (lookup :
      (CertiLean.Runtime.State.empty.allocate
        (CertiLean.Runtime.HeapObject.initialMPZ n)).1.heap address = some object) :
    address = 0 ∧ object = CertiLean.Runtime.HeapObject.initialMPZ n := by
  by_cases zero : address = 0
  · subst zero
    have fresh := CertiLean.Runtime.State.allocate_lookup CertiLean.Runtime.State.empty
      (CertiLean.Runtime.HeapObject.initialMPZ n)
    exact ⟨rfl, Option.some.inj (lookup.symm.trans fresh)⟩
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ zero] at lookup
    simp [CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty] at lookup

/-- From every memory, a fresh big number and then a fresh empty string give the header relation
of the heap of both; `ofTies` gives the relation of the heap of the big number alone. -/
example (ids : CertiLean.EmitC.ProjectionHeaderClight.Identifiers) (code : Lean.Name → Value)
    (memory : Memory.State) (n : Nat) :
    ∃ finalMemory stringMemory,
      EmbeddedHeaderHeapRelation (BlockAllocation.entry memory.nextBlock).extend.embedding
        (CertiLean.Runtime.State.empty.allocate
          (CertiLean.Runtime.HeapObject.initialMPZ n)).1.heap finalMemory ∧
      EmbeddedHeaderHeapRelation (BlockAllocation.entry memory.nextBlock).extend.extend.embedding
        ((CertiLean.Runtime.State.empty.allocate
          (CertiLean.Runtime.HeapObject.initialMPZ n)).1.allocate
            (CertiLean.Runtime.HeapObject.initialString "")).1.heap stringMemory := by
  let entry := BlockAllocation.entry memory.nextBlock
  obtain ⟨result, finalMemory, allocates⟩ :=
    Contract.digitsHeaded_allocates entry.digits.places memory (n : Int)
  have empty : EmbeddedHeaderHeapRelation entry.embedding
      CertiLean.Runtime.State.empty.heap memory := EmbeddedHeaderHeapRelation.empty
  obtain ⟨_, transition, read, _⟩ := allocates
  have one := empty.allocate (object := CertiLean.Runtime.HeapObject.initialMPZ n)
    (fun _ _ lookup => by
      simp [CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty] at lookup)
    rfl rfl transition.preservesExistingBlocks
    (.ofMpzHeader (MpzGhost.headed_mpzHeader read) transition.freshBlockValid)
  have block_eq : entry.extend.embedding 0 = memory.nextBlock := BlockAllocation.extend_new entry
  have ofTies : EmbeddedHeaderHeapRelation entry.extend.embedding
      (CertiLean.Runtime.State.empty.allocate
        (CertiLean.Runtime.HeapObject.initialMPZ n)).1.heap finalMemory := by
    refine EmbeddedHeaderHeapRelation.ofTies (ids := ids) (code := code)
      (ghost := MpzGhost.withMalloc entry CertiLean.Runtime.Heap.empty)
      (limits := RuntimeLimits.lean64) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro address object _ _ _ lookup payload
      obtain ⟨_, rfl⟩ := oneMpz_lookup lookup
      cases payload
    · intro address object _ _ _ lookup payload
      obtain ⟨_, rfl⟩ := oneMpz_lookup lookup
      cases payload
    · intro address object value _ lookup payload
      obtain ⟨rfl, rfl⟩ := oneMpz_lookup lookup
      cases payload
      rw [block_eq]
      exact read
    · intro address object lookup
      obtain ⟨rfl, -⟩ := oneMpz_lookup lookup
      exact Nat.zero_lt_one
    · intro address below
      have zero : address = 0 := Nat.lt_one_iff.mp below
      subst zero
      rw [block_eq]
      exact transition.freshBlockValid
    · intro address object lookup
      obtain ⟨-, rfl⟩ := oneMpz_lookup lookup
      exact CertiLean.Runtime.HeapObject.initialMPZ_valid n
    · intro address object lookup
      obtain ⟨-, rfl⟩ := oneMpz_lookup lookup
      exact Or.inr (Or.inr ⟨_, rfl⟩)
  obtain ⟨stringMemory, allocated⟩ :=
    exists_stringAllocationMemory (memory := finalMemory) (source := memory.nextBlock)
      (sourceOffset := 0) (byteCount := 0) (by decide) transition.freshBlockValid rfl 0
  refine ⟨finalMemory, stringMemory, ofTies, ?_⟩
  exact one.allocate
    (fun address object lookup => by
      obtain ⟨rfl, -⟩ := oneMpz_lookup lookup
      exact Nat.zero_lt_one)
    rfl transition.nextBlock.symm (stringAllocationMemory_preservesExistingBlocks allocated)
    (.stringAllocation allocated)

end CertiLean.CompCert.V318.Concrete.Runtime

end

section

/-!
# Instances of the premises of `Heap/HeaderKeeps.lean`

`OtherHeaders` holds at the empty heap in every memory and world, and at every heap with the
header relation (`EmbeddedHeaderHeapRelation.others`; `Heap/HeaderAlloc.lean` gives the relation
at heaps of big numbers and strings). With the tie of a ghost with the frame law it has the laws of
`TieKeeps` (`TieKeeps.and`), and as part of the first entry premise it gives the run of the
`lean_obj_tag` callee (`ObjectTagCalleeRuns.of_others`). Beside the tie of the headed ghost of
the route (`MpzGhost.mallocHeaded_route`) it is an invariant of the calls of the exported `Nat`
runtime functions (`CallInvariant.others`), so these calls refine under both
(`natCallsRefineAt`). They hold for every program, runtime, ghost, invariant, list of entry
premises and local.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain

variable {program : CheckedProgram} {base : Runtime.Interface}
  {ids : InlineHeaderClight.Identifiers} {projectionIds : ProjectionHeaderClight.Identifiers}
  {invariant : Runtime.State → Prop}
  {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
  {discriminant : FVarId}

/-- `OtherHeaders` at the empty heap, in every memory and every world. -/
example {sourceNext : SourceAddress} {targetNext : Block}
    (embedding : BlockEmbedding sourceNext targetNext) (memory : Memory.State) :
    OtherHeaders embedding CertiLean.Runtime.Heap.empty memory :=
  EmbeddedHeaderHeapRelation.empty.others

/-- The tie of a ghost with the frame law and `OtherHeaders` keep the laws of `TieKeeps`
together. -/
example {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation) :
    TieKeeps projectionIds fun allocation state memory =>
      MpzTied ghost entry allocation state memory ∧
        OtherHeaders allocation.embedding state.heap memory :=
  (framed.keeps projectionIds entry).and (OtherHeaders.tieKeeps projectionIds)

/-- The callee runs when the first entry premise is the tie of a ghost and `OtherHeaders`. -/
example {ghost : MpzGhost} {entry : BlockAllocation}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (discriminants :
      ∀ (sourceState : Runtime.State) (value : Runtime.Value),
        invariant sourceState →
        sourceState.read discriminant = some value →
        ObjectHeaderDiscriminant sourceState value) :
    ObjectTagCalleeRuns program base ids projectionIds invariant
      ((fun allocation sourceState memory =>
        MpzTied ghost entry allocation sourceState memory ∧
          OtherHeaders allocation.embedding sourceState.heap memory) :: premises)
      discriminant :=
  .of_others slice (.head _) (fun _ _ _ held => held.2) discriminants

/-- The tie of a headed ghost and `OtherHeaders` are an invariant of the calls of the table. -/
example {ghost : MpzGhost} {entry : BlockAllocation} [ghost.headed.Route entry] :
    Tactic.Header.NatExternal.CallInvariant projectionIds ghost.headed entry
      fun allocation state memory =>
        MpzTied ghost.headed entry allocation state memory ∧
          OtherHeaders allocation.embedding state.heap memory :=
  Tactic.Header.NatExternal.CallInvariant.mpzTied.others fun _ _ _ read =>
    MpzGhost.headed_mpzHeader read

/-- At the headed ghost of the route, the calls of the table refine under the tie and
`OtherHeaders`. -/
example {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    {directContext : Direct.Context} {caller : Clight.Function}
    {P : List (Compiler.LCNF.Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (includes :
      ContractLayer.IncludesOf Contract.NatCall.family.entries base
        (MpzGhost.withMalloc entry entryHeap).headed)
    (defines :
      ∀ (op : Source.Model.NatCallOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            ∃ parameterTypes resultType convention,
              fundef = .external (Contract.NatCall.family.entry op).external
                parameterTypes resultType convention)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withNatCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result) :
    NatCallsRefineAt
      (fun allocation state memory =>
        MpzTied (MpzGhost.withMalloc entry entryHeap).headed entry allocation state memory ∧
          OtherHeaders allocation.embedding state.heap memory)
      program base projectionIds P primitives directContext caller R :=
  Tactic.Header.NatExternal.natCallsRefineAt
    (Tactic.Header.NatExternal.CallInvariant.mpzTied.others fun _ _ _ read =>
      MpzGhost.headed_mpzHeader read)
    includes defines closed

end CertiLean.CompCert.V318.Concrete.Runtime

end

section

/-!
# Instances of the premises of `Heap/HeaderShape.lean`

The address of a heap object of any kind (a string, a big number, an array or any other kind) has
a `fields` shape, so it is a discriminant of any kind. A constructor claim, the premise of the
object `cases` routes, and a `fields` claim satisfy the premises of
`HeapInvariant.headerDiscriminants`; with an entry premise holding `OtherHeaders` they give the run
of the `lean_obj_tag` callee over the states with the heap-shape invariant. They hold for every
program, runtime, ghost, shape witness, list of entry premises and local.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Simulation.Concrete.Heap

variable {program : CheckedProgram} {base : Runtime.Interface}
  {ids : InlineHeaderClight.Identifiers} {projectionIds : ProjectionHeaderClight.Identifiers}
  {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
  {discriminant : FVarId}

/-- The address of a heap object of any kind has the shape `fields []`, so it is a discriminant of
any kind. -/
example (state : Runtime.State) (address : SourceAddress) (object : Runtime.HeapObject)
    (lookup : state.heap address = some object) :
    ObjectHeaderDiscriminant state (.heap address) :=
  (ObjectShape.Holds.fieldsHeap [] address object lookup (by
    intro _ _ _ _ _ _ _ missing
    simp at missing)).headerDiscriminant nofun

/-- A constructor claim, the premise of the object `cases` routes, gives the discriminants of any
kind. -/
example {shapes : ShapeContext} {layouts : List ConstructorLayout}
    (shape : ShapeImplies (shapes discriminant) (some (.constructor layouts)) = true) :
    ∀ (sourceState : Runtime.State) (value : Runtime.Value),
      HeapInvariant shapes sourceState → sourceState.read discriminant = some value →
        ObjectHeaderDiscriminant sourceState value :=
  HeapInvariant.headerDiscriminants shape nofun

/-- A witness that claims `fields []` for every local gives the discriminants of any kind. -/
example :
    ∀ (sourceState : Runtime.State) (value : Runtime.Value),
      HeapInvariant (fun _ => some (.fields [])) sourceState →
        sourceState.read discriminant = some value →
        ObjectHeaderDiscriminant sourceState value :=
  HeapInvariant.headerDiscriminants (ShapeImplies.refl _) nofun

/-- Over the states with the heap-shape invariant, at a `fields` claim, the callee runs when the
first entry premise is the tie of a ghost and `OtherHeaders`. -/
example {ghost : MpzGhost} {entry : BlockAllocation} {shapes : ShapeContext}
    {positions : List (Nat × List ConstructorLayout)}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (claimed : shapes discriminant = some (.fields positions)) :
    ObjectTagCalleeRuns program base ids projectionIds (HeapInvariant shapes)
      ((fun allocation sourceState memory =>
        MpzTied ghost entry allocation sourceState memory ∧
          OtherHeaders allocation.embedding sourceState.heap memory) :: premises)
      discriminant :=
  .of_others slice (.head _) (fun _ _ _ held => held.2)
    (HeapInvariant.headerDiscriminants (shape := .fields positions)
      (by rw [claimed]; exact ShapeImplies.refl _) nofun)

end CertiLean.CompCert.V318.Concrete.Runtime

end
