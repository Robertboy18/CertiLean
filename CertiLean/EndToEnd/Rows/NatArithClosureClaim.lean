/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Closure.Contracts
import CertiLean.Contract.Rows.Nat.ArithClosing
import CertiLean.Contract.Rows.Nat.ArithClosure

/-!
# The module claim of a closure body with contract calls and `Nat.sub` at the inline-closure header

A body on the line route whose owned head subtracts with `Nat.sub` before a closure application
(`ClosureOwnedBodyReady.natArithApply`) calls the C function of `Nat.sub`, whose slow path calls
the contract of `lean_nat_big_sub`. Its runtime has the contracts of `Contract.NatArith.family`
below those of the contract layer, and its contract map also sends `Nat.sub` to its C function:

* `Closing.Input.headerClosureNatRuntime input inline entry entryHeap`: the rules of
  `lean_apply_n` (`ClosureApplicationRuntimeLayer.extend`) over
  `EndToEnd.headerNatArithRuntime (input.headerProgram inline) entry entryHeap`;
* `Closing.Input.headerClosureNatProfile`: the profile of the contract route at that program and
  runtime (`BodyProfile.headerContractAt`, the data runtime layers lifted three times);
* `Closing.Input.CalleeEntryReady.headerClosureNatRefineAt`: the calls of the map
  `input.contractFunctionsNat links selection false intIds [.sub]` refine at the base runtimes
  `NatArithRun.extend (DataRuntime …) ghost` below the contract layer
  (`Input.CalleeEntryReady.closureNatSubRefineAt`). With it,
  `Closing.Input.LineCalleeReady.headerEntryClosureContractsRefinesOver` at those base runtimes
  gives an input on the line route at the inline-closure header whose body is certified by
  `ClosureCasesReadyOn` over that map the claim `ModuleEntryClosureContractsRefines` at the runtime
  `input.headerClosureNatRuntime` (compiler IR → C refinement).

Every statement holds for every input, every contract selection that slices the program and every
program with the slice of `Nat.sub`.
-/

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

/-- The rules of `lean_apply_n` over the data runtime layers over `dispatcherBase` at the
generated-main projection identifiers with the contracts of `Contract.NatArith.family` and of the
contract layer at the ghost `MpzGhost.withWord entry entryHeap`
(`EndToEnd.headerNatArithRuntime`), over the program `input.headerProgram inline`. -/
noncomputable abbrev Input.headerClosureNatRuntime (input : Input)
    (inline : input.inlineClosure = true) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) : Concrete.Runtime.Interface :=
  ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
    (headerNatArithRuntime (input.headerProgram inline) entry entryHeap)

/-- The profile of the contract route at the inline-closure header (`BodyProfile.headerContractAt`)
at the program `input.headerProgram inline` and the runtime
`input.headerClosureNatRuntime inline entry entryHeap`, with the data runtime layers lifted to the
contracts of `Contract.NatArith.family`, to the contract layer and to the closure layer
(`DataRuntimeIncludes.lift`). -/
noncomputable def Input.headerClosureNatProfile (input : Input)
    (inline : input.inlineClosure = true) (globals : GlobalInfo) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) :
    BodyProfile (input.headerProgram inline)
      (input.headerClosureNatRuntime inline entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.headerContractAt input inline globals rfl
    ((((DataRuntimeIncludes.dataRuntime _ _ _).lift _).lift _).lift _)

/--
**The calls of the contract functions and of `Nat.sub` refine at the inline-closure header, below
the contract layer over the contracts of `Contract.NatArith.family`.**

For an input whose entry is ready (`Input.CalleeEntryReady`) evaluated with the inline-closure
header (`inline`), a contract selection that slices the program (`sliced`) and a program with the
slice of `Nat.sub` (`natSliced`): for every entry world `entry` and entry heap `entryHeap`, the
calls of the map `input.contractFunctionsNat links selection false intIds [.sub]` refine under the
closure heap relation and the tie `MpzTied ghost entry` at the ghost
`ghost := MpzGhost.withWord entry entryHeap`, at the runtime
`ContractLayer.extend (NatArithRun.extend (DataRuntime dispatcherBase …) ghost) ghost`. This is
`Input.CalleeEntryReady.closureNatSubRefineAt` at the `lean_is_scalar` layer of the data runtime
lifted to `NatArithRun.extend`, and the premise `refines` of
`Input.LineCalleeReady.headerEntryClosureContractsRefinesOver` at the base runtimes
`NatArithRun.extend (DataRuntime …) ghost`, whose runtime under the closure layer is
`input.headerClosureNatRuntime inline entry entryHeap`. It holds for every input, selection and
program with those slices.
-/
theorem Input.CalleeEntryReady.headerClosureNatRefineAt {input : Input}
    (ready : input.CalleeEntryReady) (inline : input.inlineClosure = true)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    (natSliced : NatArithRun.Slice input.program .sub) (intIds : NatToIntClight.Identifiers)
    (code : Name → Value) (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    CallsRefineAt (WithCounts 0 fun allocation state memory =>
        EmbeddedClosureHeapRelation allocation.embedding code state.heap memory ∧
          ∀ premise ∈ [MpzTied (MpzGhost.withWord entry entryHeap) entry],
            premise allocation state memory)
      (input.headerProgram inline)
      (ContractLayer.extend
        (NatArithRun.extend
          (DataRuntime dispatcherBase (input.headerProgram inline)
            Program.GeneratedMainInlineHeader.identifiers.projection)
          (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap))
      Program.GeneratedMainInlineHeader.identifiers.projection [input.declaration]
      (input.contractFunctionsNat links selection false intIds [.sub]) Source.Model.prims.call := by
  have refines :=
    ready.closureNatSubRefineAt links linked
      (runtime := NatArithRun.extend
        (DataRuntime dispatcherBase (input.headerProgram inline)
          Program.GeneratedMainInlineHeader.identifiers.projection)
        (MpzGhost.withWord entry entryHeap))
      ((DataRuntimeIncludes.dataRuntime dispatcherBase (input.headerProgram inline)
        Program.GeneratedMainInlineHeader.identifiers.projection).isScalar.lift _)
      (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection) sliced
      (intIds := intIds) (ghost := MpzGhost.withWord entry entryHeap) (entry := entry)
      (code := code) (extra := [])
      (fun _ member => nomatch member) (fun _ member => nomatch member)
      ⟨fun call => by
        cases call with
        | entry member external_eq trace_eq rule =>
            exact Or.inl (Or.inr (.entry member external_eq trace_eq rule))⟩
      natSliced
  rw [program_eq_headerProgram input inline] at refines
  exact refines

end CertiLean.EndToEnd.Closing
