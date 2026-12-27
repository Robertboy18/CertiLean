/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.DivExactCheck
public import CertiLean.Tactic.Certify.Nat.Closing

/-!
# The claim of a body with calls of the exact quotients

The source model of the claims of the callee route, `Source.Model.prims.closeCalls`, has no call
of `Nat.divExact` or `Int.divExact`, whose C functions `lean_nat_div_exact` and
`lean_int_div_exact` are runtime functions of the header: a body that calls one has no terminating
run past the call. The claim of this module is at the source model with the calls of the table of
the exact quotients, `(Source.Model.prims.withTable Source.Model.ExactOp.table).closeCalls P`:
there a call of the name of an exact quotient that no declaration of `P` has is its step, and the
run continues with its result bound to the destination of the `let`. The C side is the run of the
function under the MPZ tie `MpzTied (MpzGhost.withWord entry entryHeap) entry`, at a runtime that
includes the scalar layer, the contract layer and the contracts of `Contract.NatDivExact.family`
and `Contract.IntDivExact.callEntries` at that ghost. Each exact quotient in the program has
its lowered body (`Tactic.Header.DivExact.lp64Function`) and the dependencies of that body.

* All theorems require slices only for the exact quotients that the program defines
  (`DivExact.Slices`; `DivExact.Slices.of_both` when it defines both).
  `Closing.Input.CalleeEntryReady.checkedExactRefines` obtains those slices from lookups, then
  uses the body checked under `BodyProfile.exactAt` for every caller's word ghost.
* `exactModuleRunOfSlices`: **the claim of the certified bodies of a module with calls of the exact
  quotients**, whose bodies may call each other: every declaration of the module refines
  (`ModelCallRefinesAt` at `Source.Model.prims.withTable Source.Model.ExactOp.table`). The bodies
  are `ReadyCallee.bodiesRefineAt_withExacts`, whose calls of the table are
  `Tactic.Header.DivExact.Slices.refine`; the knot is `ModelCallRefinesAt.of_bodies`.
* `DivExact.defines_of_members`: in a program with distinct definition names that defines the C
  name of each exact quotient as its lowered function, every definition there is that function.
* `exactCallRuntime`, `ExactModuleCallRefines`, `exactModuleRefinesOfSlices`: the runtime of the
  contract route `contractRuntime program entry entryHeap` extended by the calls of the contracts
  of both families, the claim there at every entry world and entry heap at `dispatcherIds`, and
  `exactModuleRunOfSlices` at it.
* `ExactCallRefines`: that claim of one declaration, at the module `[declaration]`.
* `BodyProfile.exactCall`: the profile of the dispatcher at `exactCallRuntime program entry
  entryHeap` with the calls of the exact quotients in a program with distinct definition names
  (`BodyProfile.exactCalls`), under which the body validator certifies the `let` of a call of an
  exact quotient (`ExactOp.checkCall`).
* `Closing.Input.CalleeEntryReady.exactRefinesOfSlices`: **the claim of a certified body with calls
  of the exact quotients**, for every input whose callee entry is ready, in every program with
  `DivExact.Slices`, for a declaration whose name is no exact quotient.

## Scope

Every program, every module, every input, every entry world and every entry heap that meet the
premises: the theorems are not about one example.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

section
variable
  {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {entry : BlockAllocation}
  {entryHeap : CertiLean.Runtime.Heap}
  {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
  (checkedProgramInput : program.input = certified.program)
  (callees :
    ∀ d ∈ P,
      Nonempty
        (ReadyCallee certified program runtime projectionIds P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions d))
  {checked : List (Decl .impure)} {excluded : List Name}
  (lines :
    ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
  (slices : DivExact.Slices program)
  (isScalar : IsScalarRuntimeLayer.Includes runtime)
  (layer : ContractLayer.Includes runtime (MpzGhost.withWord entry entryHeap))
  (natContracts : ContractLayer.IncludesOf Contract.NatDivExact.family.entries runtime
    (MpzGhost.withWord entry entryHeap))
  (intContracts : ContractLayer.IncludesOf Contract.IntDivExact.callEntries runtime
    (MpzGhost.withWord entry entryHeap))
  (notExtern : ∀ name ∈ Source.primNames, functions name = none)
  (notExact : ∀ op : Source.Model.ExactOp, functions op.name = none)
  {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
  (value : declaration.value = .code code) {function : Clight.Function}
  (mapped : functions declaration.name = some function)

include checkedProgramInput callees lines isScalar layer natContracts intContracts
  notExtern notExact member value mapped

include slices in
/--
**The claim of the certified bodies of a module with calls of the exact quotients.**

For a checked program assembled from `certified` (`checkedProgramInput`) in which each exact
quotient that it defines is its lowered function with its slice (`slices`), a runtime that includes
the scalar layer (`isScalar`), the contract layer (`layer`) and the contracts of both families
(`natContracts`, `intContracts`) at the ghost `MpzGhost.withWord entry entryHeap`, a module `P` each
of whose declarations has a ready callee over the top-half primitives with the partial applications
at the arities of `P` and the function map `functions` (`callees`) with a body that passes
`ContractLine.check excluded checked` (`lines`), and a function map that maps no name of a modeled
extern (`notExtern`) and no name of an exact quotient (`notExact`): every declaration of `P` whose
name `functions` maps to `function` refines its body under the MPZ tie at that ghost at the source
model with the calls of the table under the calls of `P` (`ModelCallRefinesAt`). The source table
still checks divisibility on each call.
-/
theorem exactModuleRunOfSlices :
    ModelCallRefinesAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program runtime
      projectionIds (Source.Model.prims.withTable Source.Model.ExactOp.table) P function
      declaration code :=
  ModelCallRefinesAt.of_bodies
    (fun name _ _ _ _ call => by
      rcases call with prim | ⟨op, named, -⟩
      · exact notExtern name (Source.Model.Prim.mem_primNames prim)
      · exact named ▸ notExact op)
    (ReadyCallee.bodiesRefineAt_withExacts checkedProgramInput callees lines
      ((MpzGhost.withWord_framed entry entryHeap).keeps projectionIds entry) notExact
      fun _ closed _ _ =>
        slices.refine isScalar layer natContracts intContracts (fun _ _ _ _ _ none => none) closed)
    (fun d member _ mapped => (callees d member).elim fun ready =>
      (ready.entriesCallee checkedProgramInput).parameters_length mapped)
    member value mapped

end

/-- **The definitions at the C names of the exact quotients.** In every program with distinct
definition names (`nodup`) that defines the identifier of the C name of each exact quotient as its
lowered function (`members`), every definition at that identifier is that function: the premise
`defines` of `DivExact.Slices.of_both`, for every exact quotient. -/
theorem _root_.CertiLean.Tactic.Header.DivExact.defines_of_members {program : CheckedProgram}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (members :
      ∀ op : Source.Model.ExactOp,
        (LP64ClightContext.sourceIdentifier op.symbol,
          Clight.GlobDef.function (.internal (DivExact.lp64Function op))) ∈
            program.input.definitions)
    (op : Source.Model.ExactOp) (identifier : Clight.Ident) (fundef : Clight.Fundef)
    (identifier_eq : LP64ClightContext.context.identifier op.symbol = some identifier)
    (member : (identifier, .function fundef) ∈ program.input.definitions) :
    fundef = .internal (DivExact.lp64Function op) := by
  obtain rfl := Option.some.inj identifier_eq.symm
  cases eq_of_mem_of_map_nodup nodup member (members op) rfl
  rfl

/-- The dispatcher, comparison and exact-quotient contracts at a single MPZ ghost. -/
noncomputable abbrev exactRuntimeAt (program : CheckedProgram) (ghost : MpzGhost) :
    Runtime.Interface :=
  let base := ContractLayer.extend (dispatcher program) ghost
  externalUnion base (ContractLayer.Call
    (Contract.NatDivExact.family.entries ++ Contract.IntDivExact.callEntries) ghost base)

/-- The runtime of the contract route `contractRuntime program entry entryHeap` extended by the
calls of the contracts of `Contract.NatDivExact.family` and `Contract.IntDivExact.callEntries` at
the ghost `MpzGhost.withWord entry entryHeap` (`ContractLayer.Call`). -/
noncomputable abbrev exactCallRuntime (program : CheckedProgram) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) : Runtime.Interface :=
  exactRuntimeAt program (MpzGhost.withWord entry entryHeap)

/-- `ModelCallRefinesAt` at the source model with the calls of the exact quotients
(`Source.Model.prims.withTable Source.Model.ExactOp.table`), under the MPZ tie at the ghost
`MpzGhost.withWord entry entryHeap` at `exactCallRuntime program entry entryHeap` and
`dispatcherIds`, for every entry world `entry` and entry heap `entryHeap`: the claim of the
declarations of a module `P`. -/
def ExactModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    ModelCallRefinesAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program
      (exactCallRuntime program entry entryHeap) dispatcherIds
      (Source.Model.prims.withTable Source.Model.ExactOp.table) P function declaration code

section
variable
  {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {P : List (Decl .impure)}
  {functions : Name → Option Clight.Function}
  (checkedProgramInput : program.input = certified.program)
  (callees :
    ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap), ∀ d ∈ P,
      Nonempty
        (ReadyCallee certified program (exactCallRuntime program entry entryHeap)
          dispatcherIds P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
          functions d))
  {checked : List (Decl .impure)} {excluded : List Name}
  (lines :
    ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
  (slices : DivExact.Slices program)
  (notExtern : ∀ name ∈ Source.primNames, functions name = none)
  (notExact : ∀ op : Source.Model.ExactOp, functions op.name = none)
  {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
  (value : declaration.value = .code code) {function : Clight.Function}
  (mapped : functions declaration.name = some function)

include checkedProgramInput callees lines notExtern notExact member value mapped

include slices in
/-- `exactModuleRunOfSlices` at the runtime of `ExactModuleCallRefines` at every entry world and
entry heap, which includes the scalar layer of the dispatcher (`dataRuntimeIncludes_dispatcher`),
the contract layer (`ContractLayer.includes_extend`) and the contracts of both families
(`ContractLayer.includesOf_union`): every declaration of the module refines its body. -/
theorem exactModuleRefinesOfSlices :
    ExactModuleCallRefines program P function declaration code := fun entry entryHeap =>
  exactModuleRunOfSlices (entry := entry) (entryHeap := entryHeap) checkedProgramInput
    (callees entry entryHeap) lines slices
    (((dataRuntimeIncludes_dispatcher program).isScalar.lift _).lift _)
    ((ContractLayer.includes_extend _ _).lift _)
    ((ContractLayer.includesOf_union _ _ _).mono fun _ member => List.mem_append_left _ member)
    ((ContractLayer.includesOf_union _ _ _).mono fun _ member => List.mem_append_right _ member)
    notExtern notExact member value mapped

end

/-- `ExactModuleCallRefines` at the module `[declaration]`: the claim of one declaration with calls
of the exact quotients. -/
def ExactCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ExactModuleCallRefines program [declaration] function declaration code

/-- The exact-quotient validator profile at an arbitrary ghost, so the checked body
can be instantiated at each caller's word ghost. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.exactAt
    (program : CheckedProgram) (globals : GlobalInfo) (ghost : MpzGhost)
    (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile program (exactRuntimeAt program ghost) dispatcherIds
      Config.lp64Facts.header (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.contractOver program globals
      (((dataRuntimeIncludes_dispatcher program).lift _).lift _) with
    exactCalls := some (.all definitionNamesNodup) }

/-- The profile `BodyProfile.dispatcher program globals` at `exactCallRuntime program entry
entryHeap` (`BodyProfile.contractOver` with the data layers of the dispatcher lifted twice,
`DataRuntimeIncludes.lift`), with the calls of the exact quotients in the program with the
distinct definition names `definitionNamesNodup` (`BodyProfile.exactCalls`), so that the body
validator checks the `let` of a call of an exact quotient (`ExactOp.checkCall`). -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.exactCall
    (program : CheckedProgram) (globals : GlobalInfo) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap)
    (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile program (exactCallRuntime program entry entryHeap) dispatcherIds
      Config.lp64Facts.header (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.exactAt program globals (MpzGhost.withWord entry entryHeap) definitionNamesNodup

namespace Closing.Input

variable {input : Input}

section
variable (ready : input.CalleeEntryReady) (body : input.CalleeBody)
  (slices : DivExact.Slices input.program)
  (notExact : ∀ op : Source.Model.ExactOp, op.name ≠ input.declaration.name)
  (bodyReady :
    ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReady input.programCertificate input.program
        (exactCallRuntime input.program entry entryHeap) dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        input.functions
        (ready.callee body input.program (exactCallRuntime input.program entry entryHeap))
        input.code)
  {excluded : List Name}
  (line : ContractLine.check excluded [input.declaration] input.code = true)

include ready body notExact bodyReady line

include slices in
/--
**The claim of a certified body with calls of the exact quotients.**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a program
in which each exact quotient that it defines is its lowered function with its slice (`slices`), and
a declaration whose name is no exact quotient (`notExact`): if at every entry world and entry heap
the body `input.code` is certified over the generated callee of the declaration at
`exactCallRuntime input.program entry entryHeap` and `dispatcherIds` (`CalleeBodyReady`), and passes
`ContractLine.check excluded` for some list `excluded`, then it refines under the MPZ tie at the
source model with the calls of the exact quotients (`ExactCallRefines`). It is
`exactModuleRefinesOfSlices` at the module `[input.declaration]`, whose function map
`input.functions` maps no name of a modeled extern (`CalleeEntryReady.notExtern`) and no name of an
exact quotient.
-/
theorem CalleeEntryReady.exactRefinesOfSlices :
    ExactCallRefines input.program input.function input.declaration input.code := by
  have own : input.functions input.declaration.name = some input.function := ite_eq_left rfl
  exact exactModuleRefinesOfSlices (certified := input.programCertificate) rfl
    (fun entry entryHeap d member => by
      rw [List.mem_singleton] at member
      subst member
      exact ⟨⟨ready.callee body input.program _, rfl, rfl, own, bodyReady entry entryHeap⟩⟩)
    (fun d member code value => by
      rw [List.mem_singleton] at member
      subst member
      cases value.symm.trans ready.value
      exact line)
    slices
    (fun name modeled =>
      ite_eq_right fun same : name = input.declaration.name => ready.notExtern (same ▸ modeled))
    (fun op => ite_eq_right fun same : op.name = input.declaration.name => notExact op same)
    (List.mem_singleton_self _) ready.value own

end

/-- The certification route checks the program by lookup and verifies the body once,
independently of the entry memory. Specializing its ghost supplies every caller's proof. -/
theorem CalleeEntryReady.checkedExactRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (nodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (checks : DivExact.Checks input.program)
    (outside : input.declaration.name ∉ Source.Model.ExactOp.all.map Source.Model.ExactOp.name)
    (bodyReady :
      ∀ ghost : MpzGhost,
        CalleeBodyReady input.programCertificate input.program
          (exactRuntimeAt input.program ghost) dispatcherIds [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.functions (ready.callee body input.program (exactRuntimeAt input.program ghost))
          input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    ExactCallRefines input.program input.function input.declaration input.code :=
  ready.exactRefinesOfSlices body (checks.slices nodup)
    (fun op same => outside (same ▸ List.mem_map_of_mem (Source.Model.ExactOp.mem_all op)))
    (fun entry heap => bodyReady (MpzGhost.withWord entry heap)) line

end Closing.Input

end CertiLean.EndToEnd
