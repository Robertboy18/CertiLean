/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.CoveredLeafImage
import CertiLeanTest.Heap.CoveredLeafModule
import CertiLeanTest.Heap.FieldOfCovered

/-!
# The premises of the top-level leaf calls on placed arguments

`CoveredLeafModule.returning_of_imageArguments` asks, beside the premises of
`CoveredLeafModule.leafCallRunsAbove`, that `above` and `extra` hold at the world of the
`HeapBoundary` of the image (`holds`). Proved here, for every covered module, every framed ghost,
every image and every placed memory: at the premise of caller worlds that always holds and the tie
`MpzTied ghost.headed (BlockAllocation.entry .one)`, `holds` is `HeapImage.source_mpzTied`, so the
closed calls of every covered module on placed arguments return at the top level
(`leafReturning_of_imageArguments`). Its instance at the covered module of `field`
(`Heap/FieldOfCovered.lean`) and the ghost `MpzGhost.withWord` is `field_leafReturning`.
-/

namespace CertiLeanTest.CoveredLeafImage

open Lean
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap (HeapBoundary)

/-- **The closed calls of every covered module on placed arguments return at the top level, at
the tie of every framed ghost.** For every covered module `P`, every framed ghost, every name of
a signature and every image of typed, unshared and cast arguments:
`CoveredLeafModule.returning_of_imageArguments` at `CoveredModule.toLeaf`, the premise of caller
worlds that always holds and `extra := MpzTied ghost.headed (BlockAllocation.entry .one)`
(`mpzTied_premises`, `mpzTied_heaps`), whose `holds` is `HeapImage.source_mpzTied`. -/
theorem leafReturning_of_imageArguments {moduleName : Name} {declarationNames : Array Name}
    {output : String} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule projectionIds primitives P signatures)
    {ghost : MpzGhost} (framed : ghost.Framed)
    {name : Name} {signature : CountedSignature certified program runtime}
    (signature_eq : signatures name = some signature)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + (headroom + signature.cost) < 2 ^ 31)
    (typed : ParametersTyped signature.callee.declaration.params.toList inputs.sources)
    (unshared :
      CertiLean.Source.Ownership.Invariant.ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (signature.callee.lowered.function.parameters.map Prod.snd)
        (inputs.targets initialMemory)) :
    ∃ allocation,
      HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + signature.cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          CertiLean.Source.closedCall (rt := CertiLean.Runtime.model primitives) P
              primitives.call CertiLean.Source.Model.enter CertiLean.Source.Model.leave name
              inputs.sources inputs.image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel program runtime)
                  (CertiLean.CompCert.V318.Concrete.Laws.Clight1FunctionEntry program runtime)
                  (.calling (.internal signature.callee.lowered.function)
                    (inputs.targets initialMemory) continuation
                    (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue :=
  let premises := CertiLeanTest.CoveredLeafRun.mpzTied_premises framed projectionIds
    (BlockAllocation.entry .one)
  (module.toLeaf (fun _ => none) _).returning_of_imageArguments (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) premises.1 premises.2.1 premises.2.2.1 premises.2.2.2.1
    premises.2.2.2.2.1 premises.2.2.2.2.2.1 premises.2.2.2.2.2.2.1 premises.2.2.2.2.2.2.2.1
    premises.2.2.2.2.2.2.2.2
    (CertiLeanTest.CoveredLeafModule.mpzTied_heaps ghost.headed (BlockAllocation.entry .one))
    signature_eq inputs initialMemory room typed unshared casted
    fun _ _ => ⟨trivial, HeapImage.source_mpzTied _ _ _ _⟩

open CertiLean.EndToEnd.FieldOf CertiLeanTest.Heap.FieldOf
  CertiLeanTest.Heap.FieldOfCovered in
/-- **One example: `field` on a placed pair through the leaf route.** At the covered module of
`field` (`field_coveredModule`), the ghost `MpzGhost.withWord (BlockAllocation.entry .one)
Heap.empty` (framed by `MpzGhost.withWord_framed`), every runtime interface, every pair `(m, n)` of
`UInt32` placed by `pairArguments m n` in any initial memory and every headroom with
`1 + headroom < 2 ^ 31`, the closed calls of `field` on the pair return at the top level
(`leafReturning_of_imageArguments`). -/
theorem field_leafReturning (runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface)
    (m n : UInt32) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + headroom < 2 ^ 31) :
    ∃ allocation,
      HeapBoundary Program.GeneratedMainInlineHeader.identifiers.projection
          (LocalBlock HeapImage.noLocals) (fun _ => none) headroom allocation
          (pairArguments m n).image.source ((pairArguments m n).image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          CertiLean.Source.closedCall (rt := CertiLean.Runtime.model basePrimitives)
              fieldDeclarations basePrimitives.call CertiLean.Source.Model.enter
              CertiLean.Source.Model.leave `CertiLean.EndToEnd.FieldOf.field [.heap 0]
              (pairArguments m n).image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel checked runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel checked runtime)
                  (CertiLean.CompCert.V318.Concrete.Laws.Clight1FunctionEntry checked runtime)
                  (.calling (.internal fieldLowered.function)
                    [.pointer initialMemory.nextBlock Offset.zero] continuation
                    ((pairArguments m n).image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue :=
  leafReturning_of_imageArguments (field_coveredModule runtime)
    (MpzGhost.withWord_framed (BlockAllocation.entry .one) CertiLean.Runtime.Heap.empty)
    (coveredSignatures_field runtime) (pairArguments m n) initialMemory room
    field_pairArguments_typed (field_pairArguments_unshared runtime m n)
    (field_pairArguments_casted runtime m n initialMemory)

end CertiLeanTest.CoveredLeafImage
