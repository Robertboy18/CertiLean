/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.OnceModule
public import CertiLean.Contract.Rows.Int.ArithModule

/-!
# The contract module route with once reads and the `Int` arithmetic of `lean.h`

The contract module route with the `Int` arithmetic (`CertiLean.Contract.Rows.Int.ArithModule`)
closes the calls of a module whose bodies read no closed term; the contract module route with once
reads (`CertiLean.Contract.OnceModule`) runs the members of a module whose bodies read
closed terms through their once cells, from the caller worlds where the cells are warm. This file
joins them, for every module, every selection of kinds and every table of once cells:

* `EndToEnd.IntArithOnceModuleCallRefines`: `ContractOnceModuleCallRefinesOver` at the base runtime
  `IntArithRun.extend (dispatcher program)` and `dispatcherIds`; at `P = [declaration]` it is
  `IntArithOnceCallRefines` by definition;
* `Closing.Input.contractModuleCellFunctionsInt`: the function map
  `Closing.Input.contractModuleFunctionsInt` with no function at the names of the once cells;
* `Closing.Input.CalleeEntryReady.intArithOnceModuleCallRefinesOver_linked`: for every base runtime
  with the adapted `lean_is_scalar`, if every declaration of the module has a generated callee at
  `ContractLayer.extend (IntArithRun.extend base ghost) ghost` over that map at the ghost
  `MpzGhost.withWord entry entryHeap` of every entry world and entry heap, whose body is certified
  with the once reads of the cells, and every body passes `ContractLine.check excluded []`, then
  every member refines under the closed calls of the module and the contracts over the warm cells
  (`ContractOnceModuleCallRefinesOver (IntArithRun.extend base)`);
  `intArithOnceModuleCallRefines_linked` is it at `dispatcher`.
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

/-- The claim of the contract module route with once reads and the `Int` arithmetic of `lean.h`:
`ContractOnceModuleCallRefinesOver` at the base runtime `IntArithRun.extend (dispatcher program)`
and `dispatcherIds`, whose runs are in `clightModel program (intArithRuntime program entry
entryHeap)` from the caller worlds where the once cells of `statics` are warm. At
`P = [declaration]` it is `IntArithOnceCallRefines program statics` by definition. -/
def IntArithOnceModuleCallRefines (program : CheckedProgram) (statics : OnceStatics)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ContractOnceModuleCallRefinesOver false (IntArithRun.extend (dispatcher program)) program
    dispatcherIds statics P function declaration code

namespace Closing.Input

variable {input : Input}

variable (input) in
/-- `input.contractModuleFunctionsInt members links selection intSelected intIds arithSelected`
at the names other than those of the entries of the table `cells` of once cells, and none at
those: the function map of `intArithOnceModuleCallRefinesOver_linked`, whose members read the
cells through `Primitives.withWarmCells`. -/
def contractModuleCellFunctionsInt (members : List Input) (links : List (Name × Clight.Function))
    (selection : ContractSelection) (intSelected : Bool) (intIds : NatToIntClight.Identifiers)
    (arithSelected : List IntArithClight.Kind)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Name → Option Clight.Function :=
  fun name =>
    if cells.any (·.1 == name) then none
    else input.contractModuleFunctionsInt members links selection intSelected intIds arithSelected
      name

/--
**The members of a module with once reads refine under its closed calls and the contracts over the
warm cells, the `Int` arithmetic of `lean.h` included (compiler IR → C refinement under the contract scope and
the contracts of `Contract.IntArith.family`), at every base runtime.**

For an input whose `CalleeEntryReady` holds, links `links` of extern names with Clight functions,
a base runtime `base` with the adapted `lean_is_scalar`, the slices of the selected contracts and
kinds, a module `members` none of whose names is a modeled extern (`notExtern`) and a table `cells`
of once cells, none of whose names is a declaration of the module (`undeclared`): if at the ghost
`MpzGhost.withWord entry entryHeap` of every entry world and entry heap every declaration `d` of
the module has a generated callee at `ContractLayer.extend (IntArithRun.extend base ghost) ghost`,
emitted in the context of the function section of `input`, whose lowered function the map
`input.contractModuleCellFunctionsInt … cells` maps the name of `d` to, whose context calls no
cell's name as a standard extern, with a body certified with the once reads of `cells` over the
top-half primitives with the partial applications at the arities of the module (`callees`), and
every body passes `ContractLine.check excluded []` (`lines`), then for every value `value` of the
generated type of each cell (`valueTyped`) every member refines under the closed calls of the
module and the contracts over the warm cells with the stored values `value`
(`ContractOnceModuleCallRefinesOver (IntArithRun.extend base)`).

`contractOnceModuleCallRefinesOver_of_ready` at the primitive calls of
`CalleeEntryReady.intArithModulePrimitivesRefineAt`, which refine at the map without the cells
since it maps a name only where `input.contractModuleFunctionsInt` maps it to the same function.
-/
theorem CalleeEntryReady.intArithOnceModuleCallRefinesOver_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.Slice input.program kind)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared : ∀ entry ∈ cells, ∀ d ∈ members.map Input.declaration, d.name ≠ entry.1)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (IntArithRun.extend base (MpzGhost.withWord entry entryHeap))
                (MpzGhost.withWord entry entryHeap)),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              input.contractModuleCellFunctionsInt members links selection intSelected intIds
                  arithSelected cells d.name = some callee.lowered.function ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              CalleeBodyReadyWith input.programCertificate input.program
                (ContractLayer.extend (IntArithRun.extend base (MpzGhost.withWord entry entryHeap))
                  (MpzGhost.withWord entry entryHeap)) projectionIds
                (members.map Input.declaration)
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
                (input.contractModuleCellFunctionsInt members links selection intSelected intIds
                  arithSelected cells)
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
      input.contractModuleCellFunctionsInt members links selection intSelected intIds
        arithSelected cells declaration.name = some function) :
    ContractOnceModuleCallRefinesOver false (IntArithRun.extend base) input.program projectionIds
      ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩ (members.map Input.declaration)
      function declaration code := by
  have restricts : ∀ name function,
      input.contractModuleCellFunctionsInt members links selection intSelected intIds
          arithSelected cells name = some function →
        input.contractModuleFunctionsInt members links selection intSelected intIds
          arithSelected name = some function := by
    intro name function mapped
    unfold contractModuleCellFunctionsInt at mapped
    split at mapped
    · cases mapped
    · exact mapped
  exact contractOnceModuleCallRefinesOver_of_ready rfl undeclared
    (fun entry cellMember => by
      unfold contractModuleCellFunctionsInt
      have named : (cells.any fun cellEntry => cellEntry.1 == entry.1) = true :=
        List.any_eq_true.mpr ⟨entry, cellMember, beq_self_eq_true entry.1⟩
      simp only [named, ↓reduceIte])
    callees lines
    (fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember)
    (fun entry entryHeap name arguments state finalState result typed function found =>
      ready.intArithModulePrimitivesRefineAt links linked isScalar sliced intSliced arithSliced
        notExtern entry entryHeap name arguments state finalState result typed function
        (restricts name function found))
    value valueTyped member isCode mapped

/-- **`IntArithOnceModuleCallRefines` (compiler IR → C refinement under the contract scope and the contracts of
`Contract.IntArith.family`).** `intArithOnceModuleCallRefinesOver_linked` at the runtime of the
closed theorems `dispatcher input.program`, whose `lean_is_scalar` layer is
`dataRuntimeIncludes_dispatcher`, and `dispatcherIds`, with every declaration of the module
certified at `intArithRuntime`. -/
theorem CalleeEntryReady.intArithOnceModuleCallRefines_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.Slice input.program kind)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared : ∀ entry ∈ cells, ∀ d ∈ members.map Input.declaration, d.name ≠ entry.1)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program (intArithRuntime input.program entry entryHeap),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              input.contractModuleCellFunctionsInt members links selection intSelected intIds
                  arithSelected cells d.name = some callee.lowered.function ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              CalleeBodyReadyWith input.programCertificate input.program
                (intArithRuntime input.program entry entryHeap) dispatcherIds
                (members.map Input.declaration)
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
                (input.contractModuleCellFunctionsInt members links selection intSelected intIds
                  arithSelected cells)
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
      input.contractModuleCellFunctionsInt members links selection intSelected intIds
        arithSelected cells declaration.name = some function) :
    IntArithOnceModuleCallRefines input.program
      ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩ (members.map Input.declaration)
      function declaration code :=
  ready.intArithOnceModuleCallRefinesOver_linked links linked
    (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced arithSliced undeclared
    callees notExtern lines value valueTyped member isCode mapped

end Closing.Input

end CertiLean.EndToEnd
