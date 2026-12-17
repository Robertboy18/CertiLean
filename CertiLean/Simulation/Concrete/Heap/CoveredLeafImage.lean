/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.CoveredLeafModule
import CertiLean.Simulation.Concrete.Heap.CoveredReadImage

/-!
# Covered calls with big-number leaves on the arguments of a heap image

The analogue of `CoveredModule.returning_of_imageArguments` (`Heap/CoveredImage.lean`) for a module
whose bodies may begin with `let`s of modeled externs with big-number results
(`CoveredLeafModule`), from the caller worlds of a premise `above`, keeping a premise `extra`, for
all programs:

* `BlockAllocation.entry_one_extends`: every world extends the world of no object
  `BlockAllocation.entry .one`.
* `HeapImage.source_ties`, `HeapImage.source_mpzTied`: the source state of a heap image holds no
  big number, so every ghost reads its big numbers in every world and memory, and the tie
  `MpzTied ghost (BlockAllocation.entry .one)` holds there.
* `CoveredLeafModule.returning_of_imageArguments`: for arguments placed by a heap image, some world
  carries the `HeapBoundary` of the image, and when `above` and `extra` hold there, every closed
  call of the module is matched, at every call continuation, by the call of the generated
  function, which returns a related value in a world extending the first.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Source.Ownership.Invariant (ImageUnshared)

/-- Every world extends the world of no object at the first block, `BlockAllocation.entry .one`:
it maps no address, and every block is at least the first one (`Positive.toNat_pos`). -/
theorem BlockAllocation.entry_one_extends (allocation : BlockAllocation) :
    (BlockAllocation.entry .one).Extends allocation :=
  BlockEmbedding.Extends.mk (Nat.zero_le _) (Clight.Positive.toNat_pos _)
    (fun below => absurd below (Nat.not_lt_zero _)) (fun _ _ => Clight.Positive.toNat_pos _)

/-- The source state of every heap image holds no big number: its objects are constructors
(`HeapImage.sourceFrom_heap`). So every ghost reads its big numbers, `MpzGhost.Ties`, in every world
and memory. -/
theorem HeapImage.source_ties (ghost : MpzGhost) (image : HeapImage)
    (allocation : BlockAllocation) (memory : Memory.State) :
    ghost.Ties allocation image.source.heap memory := by
  intro address object value _ lookup payload
  obtain ⟨objectFields, usizeFields, scalarBytes, constructor⟩ :=
    HeapImage.sourceFrom_heap
      (P := fun object => ∃ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes)
      (fun _ _ => ⟨_, _, _, rfl⟩) image _ (fun _ _ lookup => by cases lookup) address object
      lookup
  rw [payload] at constructor
  cases constructor

/-- The tie `MpzTied ghost (BlockAllocation.entry .one)` of every ghost holds at the source state
of every heap image, in every world and memory (`BlockAllocation.entry_one_extends`,
`HeapImage.source_ties`). -/
theorem HeapImage.source_mpzTied (ghost : MpzGhost) (image : HeapImage)
    (allocation : BlockAllocation) (memory : Memory.State) :
    MpzTied ghost (BlockAllocation.entry .one) allocation image.source memory :=
  ⟨BlockAllocation.entry_one_extends allocation,
    HeapImage.source_ties ghost image allocation memory⟩

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}

/--
**A module with extern `let`s and big-number leaves called on placed arguments returns at the top
level (claim level 1 under `above` and `extra`, all programs).** For a module `P` over
`primitives` with signatures `signatures` whose bodies are `CoveredLeafReady` at the Clight
functions `functions` and the premise `extra` (`CoveredLeafModule`), every premise `above` of
caller worlds that passes to later worlds and to larger sets of reserved blocks (`transport`,
`mono`), when `extra` ties each entry to the headed ghost `ghost.headed` (`ties`), the steps keep
it (`keeps`, `keepsIncrement`, `keepsDecrement`, `keepsRelease`, `keepsErase`, `keepsFree`,
`keepsStore`, `keepsPreserve`) and it reads the source state only through its heap (`heaps`); for
a name that `signatures` maps to `signature`, arguments placed by a heap image (`ImageArguments`)
of the parameter types (`typed`), whose owned arguments share no object with each other or with
the object fields of the image (`unshared`), fixed by the cast to the parameter types of the
generated function in the memory built from any initial memory `initialMemory` (`casted`), and
every headroom with `1 + (headroom + signature.cost) < 2 ^ 31`: some world carries the
`HeapBoundary` of the source state of the image in the placed memory, and when every such world
has `above` at no reserved block and `extra` at the source state of the image (`holds`), every
closed call of `P` of the name on the source arguments from that state is matched, at every call
continuation `continuation` (`stop` or a caller frame), by the call of the generated C function on
the C arguments: it steps to a state that returns a value to `continuation.callContinuation`, the
returning state of `Source.Claim.clightRun`, related to the source result in a world extending
the first.

From `HeapBoundary.of_imageArguments` and the top-level call of `CoveredLeafModule.leafCalls`
(`CountedClightCallReturnAbove.returnAt`, `CountedClightCallReturnAt.returning`), at `Entry` for
the owned arguments (`ImageArguments.entry`), in the heap scope of `Payload.Leaf` objects
(`HeapImage.source_childrenPresent`, `HeapImage.source_cascadeHeap`, since every constructor
payload is a leaf payload).
-/
theorem CoveredLeafModule.returning_of_imageArguments
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (module : CoveredLeafModule projectionIds primitives P functions extra signatures)
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (transport : WarmTransport above) (mono : WarmMono above)
    {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State},
        extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    (keeps : TieKeeps projectionIds extra)
    (keepsIncrement : KeepsIncrementZero extra)
    (keepsDecrement : KeepsDecrement extra)
    (keepsRelease : KeepsRelease extra)
    (keepsErase : KeepsErase extra)
    (keepsFree : KeepsFree extra)
    (keepsStore : KeepsReplaceStore extra)
    (keepsPreserve : KeepsPreserveTarget extra)
    (heaps :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃source later : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        extra allocation source memory → later.heap = source.heap → extra allocation later memory)
    {name : Name} {signature : CountedSignature certified program runtime}
    (signature_eq : signatures name = some signature)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + (headroom + signature.cost) < 2 ^ 31)
    (typed : ParametersTyped signature.callee.declaration.params.toList inputs.sources)
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (signature.callee.lowered.function.parameters.map Prod.snd)
        (inputs.targets initialMemory))
    (holds :
      ∀ allocation,
        HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
            (headroom + signature.cost) allocation inputs.image.source
            (inputs.image.target initialMemory).1 →
          above (LocalBlock HeapImage.noLocals) allocation (inputs.image.target initialMemory).1 ∧
            extra allocation inputs.image.source (inputs.image.target initialMemory).1) :
    ∃ allocation,
      HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + signature.cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave name inputs.sources inputs.image.source
              finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel program runtime)
                  (Clight1FunctionEntry program runtime)
                  (.calling (.internal signature.callee.lowered.function)
                    (inputs.targets initialMemory) continuation
                    (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue := by
  obtain ⟨allocation, boundary, related, -⟩ :=
    HeapBoundary.of_imageArguments projectionIds inputs initialMemory room
  refine ⟨allocation, boundary, fun call _ isCall => ?_⟩
  exact ((module.leafCalls transport mono ties keeps keepsIncrement keepsDecrement keepsRelease
      keepsErase keepsFree keepsStore keepsPreserve heaps (frame := []) signature_eq typed
      (by rw [List.append_nil]; exact inputs.entry unshared)
      ⟨HeapImage.source_childrenPresent inputs.wellFormed,
        (HeapImage.source_cascadeHeap _).kindHeap.mono fun _ constructor => .inl constructor⟩
      inputs.allocated call).2 headroom room).returnAt.returning isCall boundary.relation
    boundary.counts
    (fun _ held => by
      obtain ⟨_, _, lookup⟩ := held
      first | cases lookup | simp [HeapImage.noLocals] at lookup)
    (holds allocation boundary) related casted

end CertiLean.CompCert.V318.Concrete.Runtime
