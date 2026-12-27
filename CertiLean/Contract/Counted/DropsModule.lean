/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Big.Results
public import CertiLean.Contract.Counted.Module
public import CertiLean.Contract.ModuleEntries

/-!
# The members of a module with checked drops, from big arguments

`CountedDropsContractModuleCallRefinesOver` is `CountedContractModuleCallRefinesOver` from the
calls on big numbers at the dropped parameters: the function refines the body of the declaration
at every state whose arguments are big numbers at the parameters that the body drops or passes to
a call of the module (`countedBigArguments`, `State.BigParams`; every other argument is any
value). `Closing.Input.countedDropsModuleCallRefinesOver`
states it for a module whose bodies pass `ContractLine.checkCountedWith drops`, whose bodies of
the names `names` pass `bigResultBody` and whose `let`s pass `countedBigLetsModule`: the bodies
are `MpzGhost.Framed.countedDropsBigBodiesRefineOn` and the knot is
`callsRefineEntriesOn_closeCalls`.

* `CountedDropsModuleCallRefinesAtPrims primitives`: the same claim over the closed calls of `P`
  at the source primitives `primitives`; `CountedDropsContractModuleCallRefinesOver` is its
  instance at `Source.Model.prims`.
* `Closing.Input.countedDropsModuleCallRefinesAt_of`: the knot, at every source primitives: from
  the bodies of `P` refined at `primitives` with the partial applications of `P` and from the
  primitive calls of `primitives`, the members refine.
* `Closing.Input.countedDropsModuleCallRefinesOverWithBoxes`: the same claim for a module whose
  `let`s pass `countedBigLetsModuleWithBoxes`, whose `let`s may also box a UInt8, UInt16 or
  UInt32; `Closing.Input.countedDropsModuleCallRefinesOver` is its instance through
  `countedBigLetsModuleWithBoxes_of_countedBigLetsModule`.
* `Closing.Input.countedDropsModuleCallRefinesOverNats`: the claim at the source primitives with the
  calls of the table of the exported `Nat` runtime functions (`Source.Model.prims.withNatCalls`),
  for a module whose function map has no name of the table (`natFunctions`) and whose calls of the
  table refine (`nats`, `NatCallsRefineAt`): the bodies are `DropsKeeps.dropsBodiesRefineOnNats`
  at the tie of the headed ghost, with the `let`s of `bigLets_of_results` over the calls of the
  table, and a primitive call is one of
  `Source.Model.prims` or a call of the table, which no function of the map has. It holds for every
  program and every framed ghost.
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
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- `CountedContractModuleCallRefinesOver` from the calls on big numbers at the dropped
parameters, at the source primitives `primitives`: every terminating run of the body `code` of
`declaration` over the closed calls of `P` at `primitives`, from a state whose arguments are big
numbers at the parameters that the body of the declaration of `P` named `declaration.name` drops
or passes to a call of `P` (`countedBigArguments P declaration.name`;
`countedBigArguments_of_bigValues` when all arguments are big numbers), is a run of `function`
from the entries of the arguments at the parameters that are not void (`nonvoidEntries`, the
arguments of the C function, which has no parameter at a void one) under the counts and the tie,
both at the headed ghost `(ghostOf entry entryHeap).headed` (`MpzGhost.headed`) of the ghost
`ghostOf entry entryHeap` of the entry world and entry heap. -/
def CountedDropsModuleCallRefinesAtPrims (primitives : CertiLean.Runtime.Primitives)
    (base : MpzGhost → Runtime.Interface)
    (ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    countedBigArguments P declaration.name arguments state →
    bindParams (CertiLean.Runtime.model (primitives.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (primitives.closeCalls P)) .empty entryState code
        (.returned result bodyState) →
    ClightCallRunAt (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
      program
      (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
        (ghostOf entry entryHeap).headed) projectionIds function
      (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
      state (Source.Model.leave state bodyState) result

/-- `CountedDropsModuleCallRefinesAtPrims` at the source primitives `Source.Model.prims`. -/
def CountedDropsContractModuleCallRefinesOver (base : MpzGhost → Runtime.Interface)
    (ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsModuleCallRefinesAtPrims Source.Model.prims base ghostOf program projectionIds P
    function declaration code

namespace Closing

namespace Input

variable {input : Input}

/--
**The knot of the members of a module with checked drops.** For source primitives `primitives`,
a runtime `base ghost`, a ghost `ghostOf entry entryHeap`, projection identifiers `projectionIds`, a
module `P` and a function map `functions`: if every declaration of `P` has a generated callee
whose function `functions` gives its name (`callees`), the bodies of `P` refine at `primitives`
with the partial applications of `P` from the calls of `countedBigArguments P` (`refined`) and the
primitive calls of `primitives` do too (`primitiveEntries`), at the headed ghost of every entry
world and entry heap, then the function that `functions` gives the name of a declaration of `P`
refines its body at `primitives` from the arguments of its parameters that are not void
(`CountedDropsModuleCallRefinesAtPrims`): the knot `callsRefineEntriesOn_closeCalls`, and the
parameters bound at the partial applications of `P` (`Source.bindParams_withCall`). It holds for
every program and every source primitives.
-/
theorem countedDropsModuleCallRefinesAt_of {primitives : CertiLean.Runtime.Primitives}
    {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ P,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed) projectionIds P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true
              [] [] false drops callee.code)
    (refined :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        BodiesRefineOnEntries (countedBigArguments P)
          (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions)
    (primitiveEntries :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineWith
          (fun name function resultTyped arguments state finalState result =>
            countedBigArguments P name arguments state →
              EntriesRun
                (ClightCallRunAt (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
                  input.program
                  (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                    (ghostOf entry entryHeap).headed) projectionIds)
                P name function resultTyped arguments state finalState result)
          P functions primitives.call)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    CountedDropsModuleCallRefinesAtPrims primitives base ghostOf input.program projectionIds P
      function declaration code := by
  intro entry entryHeap arguments state entryState result bodyState typed big bound execution
  have length : ∀ d ∈ P, ∀ function, functions d.name = some function →
      (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length := fun d member _ mapped => by
    obtain ⟨callee, rfl, _, functionLookup, _⟩ := callees entry entryHeap d member
    cases Option.some.inj (functionLookup.symm.trans mapped)
    exact callee.parameters_length
  exact closeModuleEntries (primitiveEntries entry entryHeap) length
    (refined entry entryHeap) member value mapped arguments state entryState result bodyState
    typed big bound execution

/-- Close the same counted module relation after the box-aware local admissibility test. -/
theorem countedDropsModuleCallRefinesOverWithBoxes {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (primitives :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineOn (countedBigArguments P)
          (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P functions Source.Model.prims.call)
    {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ P,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed) projectionIds P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true
              [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    (bigLets : countedBigLetsModuleWithBoxes P names = true)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    CountedDropsContractModuleCallRefinesOver base ghostOf input.program projectionIds P function
      declaration code :=
  countedDropsModuleCallRefinesAt_of (primitives := Source.Model.prims) callees
    (fun entry entryHeap => (framed entry entryHeap).countedDropsBigBodiesRefineOnWithBoxes
      (entry := entry) rfl (callees entry entryHeap) lines bodies
      (countedBigLetsModuleWithBoxes_sound bigLets)
      (fun _ _ _ _ _ found _ _ value_eq _ inModule _ argument =>
        mem_countedCallIds found value_eq inModule argument)
      (countedBigArguments_dropsPre P))
    (fun entry entryHeap => (primitives entry entryHeap).entries (primsCall_outside notExtern))
    member value mapped

/--
**The members of a module with checked drops refine from big arguments at the dropped
parameters.**

For an input `input`, a runtime `base ghost`, a ghost `ghostOf entry entryHeap` with the frame
law at every entry world and entry heap (`framed`), projection identifiers `projectionIds`, a
module `P` and a function map `functions`: if at the headed ghost `(ghostOf entry entryHeap).headed`
of every entry world and entry heap the primitive calls refine from the calls of
`countedBigArguments P` (`primitives`; `CallsRefineAt.on` from all arguments),
every declaration of `P` has a generated callee whose body is certified at `counted = true` and at
`drops` (`callees`), every body of `P` passes `ContractLine.checkCountedWith drops excluded
checked` (`lines`), the bodies of the declarations named in `names` pass `bigResultBody P names`
(`bodies`; `bigResultNames_members` at `names = bigResultNames P`) and the `let`s of every body
pass `countedBigLetsModule P names` (`bigLets`) and no declaration of `P` has the name of a modeled
extern (`notExtern`), then the function that `functions` gives the name of a declaration of `P`
refines its body from arguments that are big numbers at the parameters that it drops or passes to
a call of `P` (`CountedDropsContractModuleCallRefinesOver`). It is
`countedDropsModuleCallRefinesOverWithBoxes`, since a module that passes `countedBigLetsModule`
passes `countedBigLetsModuleWithBoxes` (`countedBigLetsModuleWithBoxes_of_countedBigLetsModule`).
It holds for every program and every framed ghost.
-/
theorem countedDropsModuleCallRefinesOver {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (primitives :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineOn (countedBigArguments P)
          (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P functions Source.Model.prims.call)
    {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ P,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed) projectionIds P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true
              [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    (bigLets : countedBigLetsModule P names = true)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    CountedDropsContractModuleCallRefinesOver base ghostOf input.program projectionIds P function
      declaration code :=
  countedDropsModuleCallRefinesOverWithBoxes framed primitives callees lines bodies
    (countedBigLetsModuleWithBoxes_of_countedBigLetsModule bigLets) notExtern member value mapped

/--
**The members of a module with checked drops and calls of the `Nat` table refine from big
arguments at the dropped parameters.**

At the premises of `countedDropsModuleCallRefinesOver`, for a function map that has no name of the
table of the exported `Nat` runtime functions (`natFunctions`) and whose calls of the table refine
at the headed ghost of every entry world and entry heap, at every call relation within the closed
calls of `P` over the source primitives with the partial applications of `P` and the calls of the
table (`nats`, `NatCallsRefineAt`): the function that `functions` gives the name of a declaration of
`P` refines its body over the closed calls of `P` at the source primitives with the calls of the
table (`CountedDropsModuleCallRefinesAtPrims Source.Model.prims.withNatCalls`). The bodies are
`DropsKeeps.dropsBodiesRefineOnNats` at the tie of the headed ghost (`MpzGhost.Framed.dropsKeeps`),
with the `let`s of `bigLets_of_results` over the calls of the table
(`Source.Model.prims_withNatCalls_bigAt`, `Primitives.KeepsBig.withNatCalls`), and the knot is
`countedDropsModuleCallRefinesAt_of`, where a primitive call is one of `Source.Model.prims`
(`primitives`) or a call of the table, which no function of the map has. It holds for every program
and every framed ghost.
-/
theorem countedDropsModuleCallRefinesOverNats {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (primitives :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineOn (countedBigArguments P)
          (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P functions Source.Model.prims.call)
    {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ P,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed) projectionIds P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true
              [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    (bigLets : countedBigLetsModule P names = true)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (natFunctions : ∀ op : Source.Model.NatCallOp, functions op.name = none)
    (nats :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
        (R : Source.CallRel
          (CertiLean.Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
            P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).withNatCalls.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ directContext caller,
          NatCallsRefineAt (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
            input.program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed)
            projectionIds P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
            directContext caller R)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    CountedDropsModuleCallRefinesAtPrims Source.Model.prims.withNatCalls base ghostOf
      input.program projectionIds P function declaration code :=
  countedDropsModuleCallRefinesAt_of (primitives := Source.Model.prims.withNatCalls) callees
    (fun entry entryHeap =>
      have free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body :=
        fun d member body value => ContractLine.checkCountedWith_delFree (lines d member body value)
      ((framed entry entryHeap).headed.dropsKeeps projectionIds entry).dropsBodiesRefineOnNats
        (fun tied => tied.2) rfl (callees entry entryHeap) lines
        (bigLets_of_results rfl
          (fun _ _ _ _ _ step bounded _ heap =>
            Source.Model.prims_withNatCalls_bigAt step bounded heap)
          (Source.Model.prims_keepsBig.withPartialApply (GlobalInfo.ofDecls P)).withNatCalls.call
          (Source.Model.prims_keepsBig.withPartialApply _) free bodies
          (countedBigLetsModule_sound bigLets)
          (fun _ _ _ _ _ found _ _ value_eq _ inModule _ argument =>
            mem_countedCallIds found value_eq inModule argument))
        (countedBigArguments_dropsPre P) (Source.Model.prims_keepsBig.withPartialApply _) free
        natFunctions (nats entry entryHeap))
    (fun entry entryHeap name arguments state finalState result typedCall function found =>
      typedCall.2.elim
        (fun prim =>
          (primitives entry entryHeap).entries (primsCall_outside notExtern) name arguments state
            finalState result ⟨typedCall.1, prim⟩ function found)
        fun ⟨op, named, _⟩ => by
          change op.name = _ at named; subst named; rw [natFunctions op] at found; cases found)
    member value mapped

end Input

end Closing

end CertiLean.EndToEnd
