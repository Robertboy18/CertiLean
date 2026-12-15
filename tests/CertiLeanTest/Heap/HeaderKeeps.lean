/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.HeaderKeeps
import CertiLean.Tactic.Header.NatHeaders
import CertiLean.Runtime.Contract.MallocGhost

/-!
# Instances of the premises of `Heap/HeaderKeeps.lean`

`OtherHeaders` holds at the empty heap in every memory and world, and at every heap with the
header relation (`EmbeddedHeaderHeapRelation.others`; `Heap/HeaderAlloc.lean` gives the relation
at heaps of big numbers and strings). With the tie of a ghost with the frame law it has the laws of
`TieKeeps` (`TieKeeps.and`), and as part of the first entry premise it gives the run of the
`lean_obj_tag` callee (`ObjectTagCalleeRuns.of_others`). Beside the tie of the headed ghost of
the route (`MpzGhost.mallocHeaded_route`) it is an invariant of the calls of the exported `Nat`
runtime functions (`CallInvariant.others`), so these calls refine under both
(`natCallsRefineAtWith`). They hold for every program, runtime, ghost, invariant, list of entry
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
  Tactic.Header.NatExternal.natCallsRefineAtWith
    (Tactic.Header.NatExternal.CallInvariant.mpzTied.others fun _ _ _ read =>
      MpzGhost.headed_mpzHeader read)
    includes defines closed

end CertiLean.CompCert.V318.Concrete.Runtime
