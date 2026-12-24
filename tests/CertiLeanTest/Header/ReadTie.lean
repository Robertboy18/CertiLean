/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Certify.ContractArray
import CertiLean.EndToEnd.Certify.ReadTie
import CertiLean.Contract.Rows.Nat.ArithCounted
import CertiLeanTest.Header.ArraySize

/-!
# The read tie of the array route at concrete states and ghosts

The read tie (`Tactic.Certify.ArrayCall.ReadTie`) holds at the empty state in every world and
memory, from the tie of the array route there (`RouteTie.read`), and gives it back with the counts
(`ReadTie.route`); beside the tie of the headed ghost of the ghost of a heap
(`MpzGhost.ofHeap_framed`) it has the laws of the drops (`ReadTie.dropsKeeps`, `DropsKeeps.and`),
the tie premise `keeps` of `DropsKeeps.dropsCallRun`. With the calls of the table of the program
`ArraySize.testProgram` (`ReadTie.arrayCallsRefineAt`) the bodies of the empty module refine under
that joint tie at the source model with the `Array` calls (`DropsKeeps.dropsBodiesRefineOn`), and
its members refine (`ReadTie.moduleCallRunOn`). A call of the Nat arithmetic keeps the read tie
beside the counts and the tie of the ghost (`NatArithRun.clightCallRunAt_withCountsAnd`), and so do
the calls of a selection of its kinds with `Nat.mod`
(`NatArithRun.callsRefineAt_selected_withCountsAnd` at `ReadTie.natArithKeeps`).
-/

namespace CertiLeanTest.Header.ReadTie

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall
open CertiLeanTest.Header.ArraySize (testProgram testDefines)

/-- The tie of the array route holds at the empty state in every world and memory. -/
theorem routeTie_empty (strings : Prop) (allocation : BlockAllocation) (memory : Memory.State) :
    RouteTie strings allocation CertiLean.Runtime.State.empty memory :=
  ⟨fun _ _ _ _ _ found => (nomatch found), fun _ =>
    ⟨fun _ _ _ _ _ _ found => (nomatch found), fun _ _ _ _ found => (nomatch found)⟩⟩

/-- The read tie holds at the empty state (`RouteTie.read`), and with the counts there gives the
tie of the array route back (`ReadTie.route`). -/
example (strings : Prop) (allocation : BlockAllocation) (memory : Memory.State) :
    ReadTie strings allocation CertiLean.Runtime.State.empty memory ∧
      RouteTie strings allocation CertiLean.Runtime.State.empty memory :=
  ⟨(routeTie_empty strings allocation memory).read,
    (routeTie_empty strings allocation memory).read.route fun _ _ found => nomatch found⟩

/-- The tie of the headed ghost of the ghost of a heap beside the read tie has the laws of the
drops at every identifiers, world and premise. -/
example (projectionIds : ProjectionHeaderClight.Identifiers) (allocation entry : BlockAllocation)
    (heap : CertiLean.Runtime.Heap) (strings : Prop) :
    DropsKeeps projectionIds fun allocation' state memory =>
      MpzTied (MpzGhost.ofHeap allocation heap).headed entry allocation' state memory ∧
        ReadTie strings allocation' state memory :=
  ((MpzGhost.ofHeap_framed allocation heap).headed.dropsKeeps projectionIds entry).and
    (ReadTie.dropsKeeps strings projectionIds)

/-- The bodies of the empty module refine at the source model with the `Array` calls under the
counts, the tie of the headed ghost of the ghost of a heap and the read tie at the strings of
`ArraySize.testProgram` (`DropsKeeps.dropsBodiesRefineOn` at `drops = true`): the laws of the drops
are `DropsKeeps.and`, the tie of the headed ghost is the first half of the joint tie, the calls of
the table refine by `ReadTie.arrayCallsRefineAt` at the runtime extended by the contracts of
`arrayEntries` (`ArraySize.testDefines`; the kernel evaluates that the program defines no operation
of the table that changes the state), and the premises on the declarations hold at the empty
module. -/
example {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    (checkedProgramInput : testProgram.input = certified.program) (base : Runtime.Interface)
    (ghost : MpzGhost) (projectionIds : ProjectionHeaderClight.Identifiers)
    (allocation entry : BlockAllocation) (heap : CertiLean.Runtime.Heap) :
    BodiesRefineOnEntries (countedBigArguments [])
      (WithCounts 0 fun allocation' state memory =>
        MpzTied (MpzGhost.ofHeap allocation heap).headed entry allocation' state memory ∧
          ReadTie (StringsDefined testProgram) allocation' state memory)
      testProgram (externalUnion base (ContractLayer.Call arrayEntries ghost base)) projectionIds
      [] CertiLean.Source.Model.prims.withArrayCalls (fun _ => none) :=
  (((MpzGhost.ofHeap_framed allocation heap).headed.dropsKeeps projectionIds entry).and
      (ReadTie.dropsKeeps _ projectionIds)).dropsBodiesRefineOn
    (ghost := MpzGhost.ofHeap allocation heap) (primitives := CertiLean.Source.Model.prims)
    (P := []) (drops := true) (checked := []) (excluded := []) (fun tied => tied.1.2)
    checkedProgramInput (fun _ member => nomatch member) (fun _ member => nomatch member)
    (fun _ closed _ _ =>
      ReadTie.arrayCallsRefineAt (ContractLayer.includesOf_union arrayEntries base ghost)
        testDefines closed (by decide +kernel))
    (fun _ _ _ member => nomatch member) (countedBigArguments_dropsPre [])
    CertiLean.Source.Model.prims_keepsBig
    (fun _ member => nomatch member)

/-- The members of the empty module refine under the joint tie of the example above
(`ReadTie.moduleCallRunOn`): the ghost of a heap is framed (`MpzGhost.ofHeap_framed`), the calls of
the table are the ones of `ArraySize.testProgram` at the runtime extended by the contracts of
`arrayEntries` (`ArraySize.testDefines`; the kernel evaluates that the program defines no
operation of the table that changes the state), the premises on the declarations hold at the
empty module, and the empty function map maps no name (so the calls of the modeled externs refine
with no run). -/
example {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    (checkedProgramInput : testProgram.input = certified.program) (base : Runtime.Interface)
    (ghost : MpzGhost) (projectionIds : ProjectionHeaderClight.Identifiers)
    (allocation entry : BlockAllocation) (heap : CertiLean.Runtime.Heap)
    {declaration : Lean.Compiler.LCNF.Decl .impure} (member : declaration ∈ [])
    {code : Lean.Compiler.LCNF.Code .impure} (value : declaration.value = .code code)
    {function : Clight.Function} (mapped : (none : Option Clight.Function) = some function) :=
  ReadTie.moduleCallRunOn (MpzGhost.ofHeap_framed allocation heap) (entry := entry) (P := [])
    (functions := fun _ => none) (program := testProgram)
    (runtime := externalUnion base (ContractLayer.Call arrayEntries ghost base))
    (projectionIds := projectionIds) (drops := true) (checked := []) (excluded := [])
    checkedProgramInput (fun _ member => nomatch member) (fun _ member => nomatch member)
    (ContractLayer.includesOf_union arrayEntries base ghost) testDefines (by decide +kernel)
    (fun _ _ _ member => nomatch member) (countedBigArguments_dropsPre [])
    (fun _ member => nomatch member) (fun _ _ _ _ _ _ _ mapped => nomatch mapped)
    (fun _ member => nomatch member) (fun _ => rfl) member value mapped

open CertiLean.Runtime.Header.Inline CertiLean.Tactic.Header in
/-- A call of the Nat arithmetic refines its source step under the counts, the tie of the ghost
and the read tie (`NatArithRun.clightCallRunAt_withCountsAnd` at `ReadTie strings`): the read tie
survives every step that keeps the source state and the existing blocks
(`RouteTieAt.keepsPreserveTarget`) and the allocation of an MPZ object
(`RouteTieAt.allocateMPZ`). -/
example {program : CheckedProgram} {runtime : Runtime.Interface} {op : Contract.NatArith}
    (stepped : op.Stepped) {function : Clight.Function} {ghost : MpzGhost}
    {entry : BlockAllocation} [ghost.Route entry]
    (returns : NatArithRun.ReturnsApply program runtime ghost op function) (strings : Prop)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {va vb result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    (step : CertiLean.Source.Model.Prim op.source [va, vb] state finalState result) :
    ClightCallRunAt
      (WithCounts 0 fun allocation state memory =>
        MpzTied ghost entry allocation state memory ∧ ReadTie strings allocation state memory)
      program runtime projectionIds function (fun _ => True) [va, vb] state finalState result :=
  NatArithRun.clightCallRunAt_withCountsAnd stepped returns (by decide)
    (RouteTieAt.keepsPreserveTarget (count := fun _ => .uncounted) strings)
    (fun n _ _ _ _ _ _ _ tied relation preserved extension =>
      RouteTieAt.allocateMPZ n tied relation preserved extension)
    step trivial

open CertiLean.Runtime.Header.Inline CertiLean.Tactic.Header in
/-- The calls of a selection of kinds of the Nat arithmetic, `Nat.mod` included, refine under the
counts, the tie of the ghost and the read tie (`NatArithRun.callsRefineAt_selected_withCountsAnd`
at `ReadTie.natArithKeeps`): the read tie survives the steps that keep the source state and the
existing blocks, the allocation of an MPZ object, and the retained first argument of `Nat.mod`
with its count write (`ReadTie.keepsRetained`). -/
example {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
    {entry : BlockAllocation} [ghost.Route entry]
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (strings : Prop) {selected : List NatArithClight.Kind}
    (sliced : ∀ kind ∈ selected, NatArithRun.Slice program kind)
    (undeclared :
      ∀ d ∈ P, ∀ kind ∈ selected,
        CertiLean.Source.canonical d.name ≠ (NatArithRun.kindOp kind).source) :
    CallsRefineAt
      (WithCounts 0 fun allocation state memory =>
        MpzTied ghost entry allocation state memory ∧ ReadTie strings allocation state memory)
      program runtime projectionIds P (NatArithRun.selectedFunctions selected)
      CertiLean.Source.Model.prim :=
  NatArithRun.callsRefineAt_selected_withCountsAnd isScalar layer contracts
    (ReadTie.natArithKeeps strings).next sliced undeclared

end CertiLeanTest.Header.ReadTie
