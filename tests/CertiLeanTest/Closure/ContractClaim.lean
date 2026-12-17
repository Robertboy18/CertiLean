/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureContracts
import CertiLean.EndToEnd.Closing.ClosureOwned
import CertiLean.Runtime.Contract.ClosureCompare
import CertiLean.Runtime.Contract.ClosureContractLet
import CertiLean.Runtime.Contract.CountedShaped

/-!
# The claim of a closure `cases` body with contract calls, on the contract route

`Closing.moduleEntryClosureSpinesRefinesAt_closed` proves `ModuleEntryClosureSpinesRefinesAt …
extra` for a body certified by `ClosureCasesReadyOn … spines contracts …` from callers whose worlds
meet the further premises `extra`, when the typed calls of the primitives refine over `contracts`
(`contractsRefine`). The example below instantiates it on the contract route: at the map
`input.contractFunctionsTied links selection false intIds` of the contract primitives, the
runtime `ContractLayer.extend base ghost` and the one further premise `MpzTied ghost world` of a
ghost with the frame law, whose laws are those of `MpzGhost.Framed` and `MpzTied.of_heap_eq`, and
`contractsRefine` is `Input.CalleeEntryReady.closurePrimitivesRefineAt`. It holds for every input
with a ready callee, every runtime with the `lean_is_scalar` layer, every contract selection that
slices the program and every framed ghost, at the module `[input.declaration]`.

The freshness check `ClosureContractLetFresh` of `ClosureCasesReadyOn.contractLet_of_check` accepts
`let y := Nat.decEq a b` beside the locals `a` and `b` in a module of no declaration, and rejects it
when `y` is already owned or when the module has a declaration named `Nat.decEq`. The profile
`Input.headerClosureContractProfile` of those checks at the program of the header has the
projection facts (`projectionHeader`, `emittedProgram`, `composites`) that the checks of object
`let`s ask, for every input evaluated with the inline-closure header.
-/

namespace CertiLeanTest.ContractClaim

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.EndToEnd.Closing

example {applies : Bool} {spines : List (FVarId × List Nat)}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} {intIds : NatToIntClight.Identifiers} {ghost : MpzGhost}
    (framed : ghost.Framed) {world : BlockAllocation}
    {input : Input} {program : CheckedProgram}
    {runtime base : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function} {globals : GlobalInfo}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refined :
      CountedCallsRefine program runtime projectionIds P functions 0
        (Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
          P ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          Source.Model.enter Source.Model.leave))
    (entries :
      CountedCallsRefineEntries program runtime projectionIds P functions 0
        (Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
          P ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          Source.Model.enter Source.Model.leave))
    {code : Name → Value}
    (applications : CountedApplicationsRefine runtime projectionIds code applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        applyClosure closureValue values state finalState result → result.IsObject)
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code applyClosure 0
        [MpzTied ghost world])
    {function : Clight.Function} {declaration : Decl .impure} {body : Code .impure}
    (keep tagged shared : Param .impure → Bool) {room : Nat} {closures : Bool}
    (paramsNodup : (declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (sharedClosures : closures = true → ∀ param, shared param = false)
    (untagged : applies = true → ∀ param, tagged param = false)
    {paps : List Name}
    (entry :
      ∃ callee : GeneratedCallee program runtime,
        callee.declaration = declaration ∧
          callee.baseContext = input.resolved.context input.runtime ∧
          callee.lowered.function = function ∧
          ClosureCasesReadyOn input.programCertificate program runtime projectionIds P
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
            functions callee paps applies [] false spines
              (input.contractFunctionsTied links selection false intIds)
            ((callee.declaration.params.toList.filter keep).map Param.fvarId) [] room
            ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
            ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code ∧
            ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
              (source :
                CertiLean.EmitC.Simulation.PartialApplicationSourceFunction callee.directContext
                  LP64ClightContext.context f info) block,
              (clightModel program runtime).findSymbol source.identifier = some block →
                code f = .pointer block Offset.zero)
    (value : declaration.value = .code body)
    (ready : input.CalleeEntryReady) (isScalar : IsScalarRuntimeLayer.Includes base)
    (sliced : selection.Slices input.program) (layered : runtime = ContractLayer.extend base ghost)
    (programEq : program = input.program) (module : P = [input.declaration]) :
    ModuleEntryClosureSpinesRefinesAt program runtime projectionIds globals P function declaration
      body code keep tagged shared spines room closures applyClosure [MpzTied ghost world] := by
  subst layered programEq module
  exact moduleEntryClosureSpinesRefinesAt_closed checkedProgramInput refined entries applications
    resultsObjects applicationsWith
    (List.forall_mem_cons.mpr ⟨framed.keepsPreserveTarget world, fun _ member => nomatch member⟩)
    (List.forall_mem_cons.mpr ⟨framed.keepsDecrement world, fun _ member => nomatch member⟩)
    (List.forall_mem_cons.mpr ⟨framed.keepsRelease world, fun _ member => nomatch member⟩)
    (List.forall_mem_cons.mpr ⟨MpzGhost.keepsErase ghost world, fun _ member => nomatch member⟩)
    (List.forall_mem_cons.mpr ⟨framed.keepsFree world, fun _ member => nomatch member⟩)
    (List.forall_mem_cons.mpr ⟨framed.keepsIncrementZero world, fun _ member => nomatch member⟩)
    (List.forall_mem_cons.mpr ⟨framed.keepsLetAssign world, fun _ member => nomatch member⟩)
    (List.forall_mem_cons.mpr
      ⟨fun _ _ _ _ tied heap_eq => tied.of_heap_eq heap_eq, fun _ member => nomatch member⟩)
    keep tagged shared paramsNodup sharedClosures untagged entry value
    (ready.closurePrimitivesRefineAt links linked isScalar sliced framed (extra := [])
      (fun _ member => nomatch member))

/-- `let y := Nat.decEq a b`. -/
def decEqLet : LetDecl .impure :=
  { fvarId := ⟨`y⟩, binderName := `y, type := .const ``Nat []
    value := .fap ``Nat.decEq #[.fvar ⟨`a⟩, .fvar ⟨`b⟩] }

example : ClosureContractLetFresh [] [⟨`a⟩, ⟨`b⟩] [⟨`a⟩] [] [] [(⟨`b⟩, [0])] decEqLet = true := by
  decide

example : ClosureContractLetFresh [] [⟨`a⟩, ⟨`y⟩] [] [] [] [] decEqLet = false := by
  decide

example (declaration : Decl .impure) (named : declaration.name = ``Nat.decEq) :
    ClosureContractLetFresh [declaration] [] [] [] [] [] decEqLet = false := by
  simp [ClosureContractLetFresh, decEqLet, named, Utf8.Name.bytesEq_iff.mpr rfl]

example (input : Input) (inline : input.inlineClosure = true) (globals : GlobalInfo)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    let profile := input.headerClosureContractProfile inline globals entry entryHeap
    (profile.projectionHeader.isSome && profile.emittedProgram.isSome &&
      profile.composites.isSome) = true :=
  rfl

end CertiLeanTest.ContractClaim
