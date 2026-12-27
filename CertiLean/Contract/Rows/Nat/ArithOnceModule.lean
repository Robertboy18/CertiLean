/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.OnceModule
public import CertiLean.Contract.Rows.Nat.ArithCountedModule
public import CertiLean.Contract.Rows.Nat.ArithModule

/-!
# The contract module route with once reads and the Nat arithmetic of `lean.h`

The contract module route with the Nat arithmetic (`CertiLean.Contract.Rows.Nat.ArithModule`)
closes the calls of a module whose bodies read no closed term; the contract module route with once
reads (`CertiLean.Contract.OnceModule`) runs the members of a module whose bodies read
closed terms through their once cells, from the caller worlds where the cells are warm. This file
joins them, for every module, every selection of kinds and every table of once cells:

* `EndToEnd.NatArithOnceModuleCallRefines`: `ContractOnceModuleCallRefinesOver false` at the base
  runtime `NatArithRun.extend (dispatcher program)` and `dispatcherIds`;
  `EndToEnd.HeaderNatArithOnceModuleCallRefines` the same at the base runtime of
  `HeaderNatArithModuleCallRefines`, an instance of `natArithOnceModuleCallRefinesOver_linked`;
  `EndToEnd.CountedNatArithOnceModuleCallRefines` and
  `EndToEnd.HeaderCountedNatArithOnceModuleCallRefines` the same with count steps
  (`ContractOnceModuleCallRefinesOver true`);
* `Closing.Input.contractModuleCellFunctionsNat`: the function map
  `Closing.Input.contractModuleFunctionsNat` with no function at the names of the once cells;
* `Closing.Input.CalleeEntryReady.natArithOnceModuleCallRefinesOver_linked`: for every base runtime
  with the adapted `lean_is_scalar`, if every declaration of the module has a generated callee at
  `ContractLayer.extend (NatArithRun.extend base ghost) ghost` over that map at the ghost
  `MpzGhost.withWord entry entryHeap` of every entry world and entry heap, whose body is certified
  with the once reads of the cells at `counted`, and every body passes `ContractLine.check
  excluded []` (`ContractLine.checkCounted excluded []` at `counted = true`), then every member
  refines under the closed calls of the module and the contracts over the warm cells
  (`ContractOnceModuleCallRefinesOver counted (NatArithRun.extend base)`);
  `natArithOnceModuleCallRefines_linked` is it at `dispatcher`.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

/-- The claim of the contract module route with once reads and the Nat arithmetic of `lean.h`:
`ContractOnceModuleCallRefinesOver` at the base runtime `NatArithRun.extend (dispatcher program)`
and `dispatcherIds`, whose runs are in `clightModel program (natArithRuntime program entry
entryHeap)` from the caller worlds where the once cells of `statics` are warm. -/
def NatArithOnceModuleCallRefines (program : CheckedProgram) (statics : OnceStatics)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ContractOnceModuleCallRefinesOver false (NatArithRun.extend (dispatcher program)) program
    dispatcherIds statics P function declaration code

/-- `NatArithOnceModuleCallRefines` at the inline-closure header:
`ContractOnceModuleCallRefinesOver` at the base runtime of `HeaderNatArithModuleCallRefines`, the
data runtime layers over `dispatcherBase` at the generated-main projection identifiers with the
contracts of `Contract.NatArith.family`, whose runs are in `clightModel program
(headerNatArithRuntime program entry entryHeap)` from the caller worlds where the once cells of
`statics` are warm. -/
def HeaderNatArithOnceModuleCallRefines (program : CheckedProgram) (statics : OnceStatics)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ContractOnceModuleCallRefinesOver false
    (NatArithRun.extend
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection))
    program Program.GeneratedMainInlineHeader.identifiers.projection statics P function declaration
    code

/-- `NatArithOnceModuleCallRefines` under the counts: `ContractOnceModuleCallRefinesOver true` at
the base runtime `NatArithRun.extend (dispatcher program)` and `dispatcherIds`, whose runs are in
`clightModel program (natArithRuntime program entry entryHeap)` from the caller worlds where every
heap object has its count and the once cells of `statics` are warm. -/
def CountedNatArithOnceModuleCallRefines (program : CheckedProgram) (statics : OnceStatics)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ContractOnceModuleCallRefinesOver true (NatArithRun.extend (dispatcher program)) program
    dispatcherIds statics P function declaration code

/-- `CountedNatArithOnceModuleCallRefines` at the inline-closure header:
`ContractOnceModuleCallRefinesOver true` at the base runtime of `HeaderNatArithModuleCallRefines`,
whose runs are in `clightModel program (headerNatArithRuntime program entry entryHeap)`. -/
def HeaderCountedNatArithOnceModuleCallRefines (program : CheckedProgram) (statics : OnceStatics)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ContractOnceModuleCallRefinesOver true
    (NatArithRun.extend
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection))
    program Program.GeneratedMainInlineHeader.identifiers.projection statics P function declaration
    code

namespace Closing.Input

variable {input : Input}

variable (input) in
/-- `input.contractModuleFunctionsNat members links selection intSelected intIds natSelected`
at the names other than those of the entries of the table `cells` of once cells, and none at
those: the function map of `natArithOnceModuleCallRefinesOver_linked`, whose members read the
cells through `Primitives.withWarmCells`. -/
def contractModuleCellFunctionsNat (members : List Input) (links : List (Name × Clight.Function))
    (selection : ContractSelection) (intSelected : Bool) (intIds : NatToIntClight.Identifiers)
    (natSelected : List NatArithClight.Kind)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Name → Option Clight.Function :=
  fun name =>
    if cells.any (·.1 == name) then none
    else input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
      name

/--
**The members of a module with once reads refine under its closed calls and the contracts over the
warm cells, the Nat arithmetic of `lean.h` included (compiler IR → C refinement under the contract scope and
the contracts of `Contract.NatArith.family`), at every base runtime.**

For an input whose `CalleeEntryReady` holds, links `links` of extern names with Clight functions,
a base runtime `base` with the adapted `lean_is_scalar`, the slices of the selected contracts and
kinds, none of which is `Nat.mod` without count steps (`noMod`), with count steps no `Int.ofNat`
selected (`intFree`), a module `members` none of whose names is a modeled
extern (`notExtern`) and a table `cells` of once cells, none of whose names is a declaration of the
module (`undeclared`): if at the ghost
`MpzGhost.withWord entry entryHeap` of every entry world and entry heap every declaration `d` of
the module has a generated callee at `ContractLayer.extend (NatArithRun.extend base ghost) ghost`,
emitted in the context of the function section of `input`, whose lowered function the map
`input.contractModuleCellFunctionsNat … cells` maps the name of `d` to, whose context calls no
cell's name as a standard extern, with a body certified at `counted` with the once reads of `cells`
over the top-half primitives with the partial applications at the arities of the module
(`callees`), and every body passes `ContractLine.check excluded []` (`ContractLine.checkCounted
excluded []` at `counted = true`, `lines`), then for every value `value` of the
generated type of each cell (`valueTyped`) every member refines under the closed calls of the
module and the contracts over the warm cells with the stored values `value`
(`ContractOnceModuleCallRefinesOver counted (NatArithRun.extend base)`).

`contractOnceModuleCallRefinesOver_of_ready` at the primitive calls of
`CalleeEntryReady.natArithModulePrimitivesRefineAt` (with count steps
`CalleeEntryReady.countedNatArithPrimitivesRefineAt`), which refine at the map without the
cells since it maps a name only where `input.contractModuleFunctionsNat` maps it to the same
function.
-/
theorem CalleeEntryReady.natArithOnceModuleCallRefinesOver_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {counted : Bool} (noMod : counted = false → NatArithClight.Kind.mod ∉ natSelected)
    (intFree : counted = true → intSelected = false)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared : ∀ entry ∈ cells, ∀ d ∈ members.map Input.declaration, d.name ≠ entry.1)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (NatArithRun.extend base (MpzGhost.withWord entry entryHeap))
                (MpzGhost.withWord entry entryHeap)),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              input.contractModuleCellFunctionsNat members links selection intSelected intIds
                  natSelected cells d.name = some callee.lowered.function ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              CalleeBodyReadyWith input.programCertificate input.program
                (ContractLayer.extend (NatArithRun.extend base (MpzGhost.withWord entry entryHeap))
                  (MpzGhost.withWord entry entryHeap)) projectionIds
                (members.map Input.declaration)
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
                (input.contractModuleCellFunctionsNat members links selection intSelected intIds
                  natSelected cells)
                callee counted [] cells false false callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        (bif counted then ContractLine.checkCounted excluded [] code
          else ContractLine.check excluded [] code) = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleCellFunctionsNat members links selection intSelected intIds
        natSelected cells declaration.name = some function) :
    ContractOnceModuleCallRefinesOver counted (NatArithRun.extend base) input.program projectionIds
      ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩ (members.map Input.declaration)
      function declaration code := by
  have restricts : ∀ name function,
      input.contractModuleCellFunctionsNat members links selection intSelected intIds
          natSelected cells name = some function →
        input.contractModuleFunctionsNat members links selection intSelected intIds
          natSelected name = some function := by
    intro name function mapped
    unfold contractModuleCellFunctionsNat at mapped
    split at mapped
    · cases mapped
    · exact mapped
  refine contractOnceModuleCallRefinesOver_of_ready rfl undeclared
    (fun entry cellMember => by
      unfold contractModuleCellFunctionsNat
      have named : (cells.any fun cellEntry => cellEntry.1 == entry.1) = true :=
        List.any_eq_true.mpr ⟨entry, cellMember, beq_self_eq_true entry.1⟩
      simp only [named, ↓reduceIte])
    callees lines
    (fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember)
    ?_ value valueTyped member isCode mapped
  cases counted with
  | false =>
    exact fun entry entryHeap name arguments state finalState result typed function found =>
      ready.natArithModulePrimitivesRefineAt links linked isScalar sliced intSliced natSliced
        (noMod rfl) notExtern entry entryHeap name arguments state finalState result typed function
        (restricts name function found)
  | true =>
    cases intFree rfl
    exact fun entry entryHeap name arguments state finalState result typed function found =>
      ready.countedNatArithPrimitivesRefineAt (ghost := MpzGhost.withWord entry entryHeap)
        (entry := entry) links linked isScalar sliced natSliced notExtern name arguments state
        finalState result typed function (restricts name function found)

/-- **`NatArithOnceModuleCallRefines` (compiler IR → C refinement under the contract scope and the contracts of
`Contract.NatArith.family`).** `natArithOnceModuleCallRefinesOver_linked` at the runtime of the
closed theorems `dispatcher input.program`, whose `lean_is_scalar` layer is
`dataRuntimeIncludes_dispatcher`, and `dispatcherIds`, with every declaration of the module
certified at `natArithRuntime`. -/
theorem CalleeEntryReady.natArithOnceModuleCallRefines_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (noMod : NatArithClight.Kind.mod ∉ natSelected)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared : ∀ entry ∈ cells, ∀ d ∈ members.map Input.declaration, d.name ≠ entry.1)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program (natArithRuntime input.program entry entryHeap),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              input.contractModuleCellFunctionsNat members links selection intSelected intIds
                  natSelected cells d.name = some callee.lowered.function ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              CalleeBodyReadyWith input.programCertificate input.program
                (natArithRuntime input.program entry entryHeap) dispatcherIds
                (members.map Input.declaration)
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
                (input.contractModuleCellFunctionsNat members links selection intSelected intIds
                  natSelected cells)
                callee false [] cells false false callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.check excluded [] code = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleCellFunctionsNat members links selection intSelected intIds
        natSelected cells declaration.name = some function) :
    NatArithOnceModuleCallRefines input.program
      ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩ (members.map Input.declaration)
      function declaration code :=
  ready.natArithOnceModuleCallRefinesOver_linked (counted := false) links linked
    (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced natSliced
    (fun _ => noMod) nofun undeclared callees notExtern lines value valueTyped member isCode mapped

end Closing.Input

end CertiLean.EndToEnd
