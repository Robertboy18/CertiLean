/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.IntOfNat
import CertiLean.Contract.Rows.Nat.ArithCounted

/-!
# `Int.ofNat` under the counts of the heap

`IntOfNat.clightCallRunAt` relates a call of the Clight1 `lean_nat_to_int` to the source step of
`Int.ofNat` under every invariant that the call keeps, that admits the call of
`lean_big_size_t_to_int` and that grows with the fresh MPZ object of a word from `2 ^ 31` on. This
module gives the instance at the invariant of the counted routes,
`WithCounts 0 (MpzTied ghost entry)` at every ghost of the route (`MpzGhost.Route`, such as
`MpzGhost.withWord entry entryHeap` and the headed ghost of `MpzGhost.withMalloc entry entryHeap`):
the counts of every heap object (`CountsReady 0`) beside the memory-reading tie of the contract
route.

* `admits_route`: at the tie, the contract of `lean_big_size_t_to_int` admits the call on every
  word of its domain, from the fresh MPZ object that every ghost of the route allocates
  (`Contract.Satisfiable.allocates`).
* `clightCallRunAt_withCounts`: the step keeps the counts of the earlier objects
  (`NatArithRun.withCounts_keeps`), and the fresh MPZ object has, at its block, the count 1 in a
  writable `m_rc` field (the contract `BigSizeToInt`, carried to the return by
  `tagged_callReturn`), which encodes its single-threaded count (`NatArithRun.withCounts_grows`);
  the admitted call is `admits_route` at the tie.
* `callsRefineAt_prim_withCounts`: the typed calls of the modeled externs refine over
  `functions ids` under that invariant (`callsRefineAt_prim_of`).
* `Closing.Input.CalleeEntryReady.countedCallRunAt_withInt`: a body with count steps certified
  over `input.contractFunctionsTied links selection intSelected intIds`, `Int.ofNat` selected or
  not, and a further map runs under that invariant (`CalleeEntryReady.countedCallRunAt_with` with
  the calls of `Int.ofNat` in the further map).

It holds for every program with the slice of `lean_nat_to_int`, every entry world and entry heap,
every ghost of the route, and every runtime that includes the adapted `lean_is_scalar` and the
contracts of the layer.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntOfNat

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.NatToIntClight (clight1NatToIntFunction Identifiers)
open CertiLean.Tactic.Header.NatArithRun (withCounts_keeps withCounts_grows)

variable {program : CheckedProgram} {runtime : Runtime.Interface} {ids : Identifiers}

/--
The premise `admits` of `clightCallRunAt` at the memory-reading invariant `MpzTied ghost entry`,
for every ghost `ghost` of the route at `entry` (`MpzGhost.Route`): from a memory related to the
source state where the tie holds, every memory that preserves its blocks has an admitted call of
`lean_big_size_t_to_int` on the word of every `n` in `[2 ^ 31, 2 ^ 63)`. The blocks of the entry
world are blocks of the world, which the relation makes valid, so the ghost is satisfiable there
(`MpzGhost.Route.satisfiable`) and its fresh MPZ object of the word (`Contract.Allocates`) is the
outcome of the contract.
-/
theorem admits_route {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    {projectionIds : ProjectionHeaderClight.Identifiers} {state : CertiLean.Runtime.State}
    {n : Nat} (large : 2 ^ 31 ≤ n) (small : n < Source.Model.bound)
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory laterMemory : Memory.State}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (tied : MpzTied ghost entry allocation state memory)
    (preserved : memory.PreservesExistingBlocks laterMemory) :
    ∃ bigResult bigMemory,
      BigSizeToInt ghost [.long (UInt64.ofNat n)] laterMemory bigResult bigMemory := by
  have boundEq : Source.Model.bound = 2 ^ 63 := rfl
  have word : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have valid : ∀ ⦃address : SourceAddress⦄, address < entry.sourceNext →
      laterMemory.validBlock (entry.embedding address) := by
    intro address below
    rw [← tied.1.toBlock_eq below]
    refine preserved.validBlock ?_
    unfold Memory.State.validBlock
    rw [relation.targetNext_eq]
    exact allocation.embedding.maps_below (Nat.lt_of_lt_of_le below tied.1.sourceBound)
  obtain ⟨result, finalMemory, resultEq, allocated, fresh, kept, count, writable⟩ :=
    (route.satisfiable valid).allocates ((UInt64.ofNat n).toNat : Int)
  exact ⟨result, finalMemory, _, rfl, by rw [word]; exact large, by rw [word]; omega, resultEq,
    allocated, fresh, kept, count, writable⟩

/--
**A call of `Int.ofNat` refines its source step under the counts of the heap.** For identifiers
`ids` under the slice of `program`, every ghost `ghost` of the route at `entry`
(`MpzGhost.Route`), and a runtime that includes the adapted `lean_is_scalar` and the contracts of
the layer at `ghost`, every typed source step of `Int.ofNat` has a `ClightCallRunAt` of the Clight1
`lean_nat_to_int` at the invariant `WithCounts 0 (MpzTied ghost entry)`: `clightCallRunAt` with the
counts kept (`withCounts_keeps`) and grown by the fresh MPZ object with the count 1
(`withCounts_grows`), and the call of `lean_big_size_t_to_int` admitted at the tie
(`admits_route`).
-/
theorem clightCallRunAt_withCounts (slice : Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost} {entry : BlockAllocation}
    [route : ghost.Route entry] (contracts : ContractLayer.IncludesOf layerRegistry runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim ``Int.ofNat [va] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (WithCounts 0 (MpzTied ghost entry)) program runtime projectionIds
      (clight1NatToIntFunction NatComparison.objectPointer ids) resultTyped [va] state finalState
      result :=
  clightCallRunAt slice isScalar contracts route.framed
    (by
      intro _ large small _ _ _ _ _ relation both preserved
      exact admits_route large small relation both.2 preserved)
    withCounts_keeps
    (by
      intro _ _ _ allocates _ _ _ _ _ relation both extension laterNext preserved reading count
        writable
      exact withCounts_grows (by decide) allocates relation both extension laterNext preserved
        reading count writable)
    step typed

/--
**`Int.ofNat` refines on the call route under the counts of the heap.** For identifiers `ids`
under the slice of `program`, every ghost `ghost` of the route at `entry` (`MpzGhost.Route`), a
runtime that includes the adapted `lean_is_scalar` and the contracts of the layer at `ghost`, and
every module `P` that declares no name whose canonical name is `Int.ofNat` (`undeclared`), the typed
calls of the modeled externs (`Source.Model.prim`) refine over `functions ids` under
`WithCounts 0 (MpzTied ghost entry)` (`CallsRefineAt`): `callsRefineAt_prim_of` at
`clightCallRunAt_withCounts`.
-/
theorem callsRefineAt_prim_withCounts (slice : Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost} {entry : BlockAllocation}
    [route : ghost.Route entry] (contracts : ContractLayer.IncludesOf layerRegistry runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ ``Int.ofNat) :
    CallsRefineAt (WithCounts 0 (MpzTied ghost entry)) program runtime projectionIds P
      (functions ids) Source.Model.prim :=
  callsRefineAt_prim_of
    (fun step typed => clightCallRunAt_withCounts slice isScalar contracts step typed) undeclared

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntOfNat

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

namespace Closing.Input

variable {input : Input}

/--
**The body of a declaration with count steps runs under the counts and the tie, with or without
`Int.ofNat`, linked with header-row and conversion functions, the comparisons and the calls of a
further map (compiler IR → C refinement under the contract scope).**

`CalleeEntryReady.countedCallRunAt_with` at every selection `intSelected` of `Int.ofNat` whose
slice is in `input.program` when selected (`intSliced`), at the ghost
`MpzGhost.withWord entry entryHeap` of the route: if the typed primitive calls refine over a map
`extra` under `WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)` (`extraRefined`)
and the body is certified at `counted = true` over
`input.contractFunctionsTied links selection intSelected intIds` and, at the other names, `extra`,
every terminating run of the body with the calls of the declaration closed, entered with arguments
of the parameter types, is a `ClightCallRunAt` of `input.function` under that invariant. The calls
of `Int.ofNat` join `extra` (`IntOfNat.callsRefineAt_prim_withCounts`, `CallsRefineAt.or`): the
fresh MPZ object of a call has the count 1 that the counts of the heap need.
-/
theorem CalleeEntryReady.countedCallRunAt_withInt (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    {extra : Name → Option Clight.Function}
    (extraRefined :
      CallsRefineAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
        input.program (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap))
        projectionIds [input.declaration] extra Source.Model.prims.call)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program
        (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)) projectionIds
        [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => (input.contractFunctionsTied links selection intSelected intIds name).or
          (extra name))
        (ready.callee body input.program
          (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap))) true [] input.code)
    {excluded : List Name}
    (line : ContractLine.checkCounted excluded [input.declaration] input.code = true) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped input.declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration]))
          input.declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration])) .empty
          entryState input.code (.returned result bodyState) →
      ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
        input.program (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap))
        projectionIds input.function (GeneratedValueType · input.declaration.type) arguments state
        (Source.Model.leave state bodyState) result :=
  ready.countedCallRunAt_with body links linked isScalar sliced (intIds := intIds)
    (MpzGhost.withWord_framed entry entryHeap)
    (extra := fun name => (cond intSelected (Contract.IntOfNat.functions intIds name) none).or
      (extra name))
    (CallsRefineAt.or
      (by
        cases intSelected
        · intro _ _ _ _ _ _ _ mapped
          cases mapped
        · exact Contract.IntOfNat.callsRefineAt_prim_withCounts (intSliced rfl) (isScalar.lift _)
            (ContractLayer.includesOf_extend _ _) (ready.canonical_ne (by decide +kernel)))
      extraRefined)
    (by simpa only [contractFunctionsTied, Bool.cond_false, Option.or_none, Option.or_assoc]
      using bodyReady)
    line

end Closing.Input

end CertiLean.EndToEnd
