/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.DropsModuleTails
public import CertiLean.Contract.Counted.OwnedModule

/-!
# The members of a module at the owned-locals flow, at every framed ghost

* `OwnedFlow.flagsOf P costs`, `OwnedFlow.objectsOf P`: the borrow flags with the costs `costs`
  and the object types of the declarations of a module, by name; `CountedSignature.tables_eq`:
  the counted signatures of the declarations of a module with distinct names have them.
* `Closing.Input.ownedModuleCallRefinesChecked`: the claim below at those tables, from premises
  that read only the module (`ownedFlowCheck`, `OwnedFlow.callTypesCheck` in the context of the
  function section), with the signatures of `CountedSignature.exists_of_callees`.

`Closing.Input.ownedModuleCallRefinesOver`: the claim `ContractModuleCallRefinesOnPrims` at the
source primitives with the `Array` and the `Nat` calls, from the calls of
`OwnedFlow.CallPre flags objects`, for a module whose declarations have counted signatures at the
runtime of every entry world and entry heap, at the premises of
`DropsKeeps.ownedModuleCallRefinesAt`. The tables `flags` and `objects` do not depend on the ghost:
the signatures of every ghost give them (`signatureFlagsCosts`, `signatureObjects`), since both
read only the declaration and the cost of a signature. The tie of the headed ghost has the laws of
the drops (`MpzGhost.Framed.dropsKeeps`). It holds for every program and every framed ghost.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC

/-- The borrow flags of the parameters of the declaration of `P` named `name` and the cost
`costs name`; no entry at a name that no declaration of `P` has. -/
def OwnedFlow.flagsOf (P : List (Decl .impure)) (costs : Name → Nat) :
    Name → Option (List Bool × Nat) :=
  fun name => (P.find? (·.name == name)).map fun d => (d.params.toList.map (·.borrow), costs name)

/-- Whether the parameters and the result of the declaration of `P` named `name` have object
types (`Direct.isObjectType`); a name that no declaration of `P` has has none. -/
def OwnedFlow.objectsOf (P : List (Decl .impure)) : Name → List Bool × Bool :=
  fun name => match P.find? (·.name == name) with
    | some d =>
        (d.params.toList.map fun parameter => Direct.isObjectType parameter.type,
          Direct.isObjectType d.type)
    | none => ([], false)

/-- **The tables of counted signatures of a module are the tables of the module.** For a module
`P` with distinct names (`nodup`) and signatures that give every declaration of `P` a signature
of it (`members`), whose declarations are in `P` under their own names (`member`) and whose costs
are `costs` (`cost_eq`): the borrow flags and costs of the signatures are `OwnedFlow.flagsOf P
costs`, their object types are `OwnedFlow.objectsOf P`, and their parameters are those of the
declarations of `P` that `find?` gives by name. -/
theorem CountedSignature.tables_eq
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (nodup : (P.map (·.name)).Nodup)
    (members :
      ∀ d ∈ P, ∃ signature, signatures d.name = some signature ∧ signature.callee.declaration = d)
    (member :
      ∀ name signature, signatures name = some signature →
        signature.callee.declaration ∈ P ∧ signature.callee.declaration.name = name)
    (costs : Name → Nat)
    (cost_eq : ∀ name signature, signatures name = some signature → signature.cost = costs name) :
    signatureFlagsCosts signatures = OwnedFlow.flagsOf P costs ∧
      signatureObjects signatures = OwnedFlow.objectsOf P ∧
      (fun callee => (signatures callee).map fun signature =>
        signature.callee.declaration.params.toList) =
        fun callee => (P.find? (·.name == callee)).map (·.params.toList) := by
  have lookup : ∀ name,
      (signatures name).map (·.callee.declaration) = P.find? (·.name == name) := by
    intro name
    cases found : signatures name with
    | some signature =>
        obtain ⟨inP, named⟩ := member name signature found
        rw [Option.map_some, ← named,
          CertiLean.Source.Readback.find?_name_of_mem nodup inP]
    | none =>
        refine (List.find?_eq_none.2 fun d inP same => ?_).symm
        obtain ⟨signature, found', -⟩ := members d inP
        rw [beq_iff_eq.1 same, found] at found'
        cases found'
  refine ⟨funext fun name => ?_, funext fun name => ?_, funext fun name => ?_⟩
  · show (signatures name).map _ = (P.find? (·.name == name)).map _
    rw [← lookup name]
    cases found : signatures name with
    | none => rfl
    | some signature => simp only [Option.map_some, cost_eq name signature found]
  · simp only [signatureObjects, OwnedFlow.objectsOf, ← lookup name]
    cases signatures name <;> rfl
  · show (signatures name).map (fun signature => signature.callee.declaration.params.toList) =
      (P.find? (·.name == name)).map (·.params.toList)
    rw [← lookup name]
    cases signatures name <;> rfl

end CertiLean.CompCert.V318.Concrete.Runtime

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

namespace Closing

namespace Input

variable {input : Input}

/--
**The members of a module at the owned-locals flow refine from the entry premises of the
ownership contract, at every framed ghost.**

For a runtime `base ghost`, a ghost `ghostOf entry entryHeap` with the frame law at every entry
world and entry heap (`framed`), projection identifiers `projectionIds`, a module `P` and a
function map `functions`: if at every entry world and entry heap there are counted signatures at
the runtime of the headed ghost whose borrow flags and costs are `flags` and whose object types are
`objects` (`signatureFlagsCosts`, `signatureObjects`), with the premises `callees`, `primitive`,
`flowsChecked` and `callsTyped` of `DropsKeeps.ownedModuleCallRefinesAt` (`signed`), and the other
premises of that theorem hold at every entry world and entry heap (`lines`, `natFunctions`,
`arrays`, `nats`, `primitiveRuns` from the calls of `OwnedFlow.CallPre flags objects`,
`notExtern`, `notArray`), then the function that `functions` gives the name of a declaration of
`P` refines its body over the closed calls of `P` at the source primitives with the `Array` and
the `Nat` calls from the calls of `OwnedFlow.CallPre flags objects`
(`ContractModuleCallRefinesOnPrims`). It is `DropsKeeps.ownedModuleCallRefinesAt` at the tie of
the headed ghost (`MpzGhost.Framed.dropsKeeps`) and the certificate of the input. It holds for
every program and every framed ghost.
-/
theorem ownedModuleCallRefinesOver {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {flags : Name → Option (List Bool × Nat)} {objects : Name → List Bool × Bool} {drops : Bool}
    (signed :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∃ signatures : Name → Option (CountedSignature input.programCertificate input.program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed)),
          signatureFlagsCosts signatures = flags ∧ signatureObjects signatures = objects ∧
          (∀ d ∈ P, ∃ signature, signatures d.name = some signature ∧
            signature.callee.declaration = d ∧
            signature.callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some signature.callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed) projectionIds P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions
              signature.callee true [] [] false drops signature.callee.code) ∧
          (∀ name arguments state finalState result,
            (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls P)).withArrayCalls.withNatCalls.call
              name arguments state finalState result →
              signatures name = none) ∧
          (∀ name signature, signatures name = some signature →
            ∃ fuel, ownedFlowCheck flags fuel
              (CertiLean.Runtime.ownedArguments
                (signature.callee.declaration.params.toList.map (·.borrow))
                (signature.callee.declaration.params.toList.map (·.fvarId)))
              signature.callee.code = some signature.cost) ∧
          ∀ name signature, signatures name = some signature →
            OwnedFlow.callTypesCheck signature.callee.directContext
              (fun callee => (signatures callee).map fun calleeSignature =>
                calleeSignature.callee.declaration.params.toList)
              objects signature.callee.code = true)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (natFunctions : ∀ op : Source.Model.NatCallOp, functions op.name = none)
    (arrays :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
        (R : Source.CallRel
          (CertiLean.Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls P)).withArrayCalls.withNatCalls.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ directContext caller,
          TableCallsRefineAt Source.Model.ArrayOp.table
            (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed)
            projectionIds P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
            directContext caller R)
    (nats :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
        (R : Source.CallRel
          (CertiLean.Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls P)).withArrayCalls.withNatCalls.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ directContext caller,
          NatCallsRefineAt (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
            input.program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed)
            projectionIds P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
            directContext caller R)
    (primitiveRuns :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineOn (OwnedFlow.CallPre flags objects)
          (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P functions Source.Model.prims.call)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (notArray : ∀ op : Source.Model.ArrayOp, functions op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ContractModuleCallRefinesOnPrims Source.Model.prims.withArrayCalls.withNatCalls
      (OwnedFlow.CallPre flags objects) base ghostOf input.program projectionIds P function
      declaration code := by
  intro entry entryHeap
  obtain ⟨signatures, rfl, rfl, callees, primitive, flowsChecked, callsTyped⟩ :=
    signed entry entryHeap
  exact ((framed entry entryHeap).headed.dropsKeeps projectionIds entry).ownedModuleCallRefinesAt
    (certified := input.programCertificate) rfl callees lines primitive flowsChecked callsTyped
    natFunctions (arrays entry entryHeap) (nats entry entryHeap) (primitiveRuns entry entryHeap)
    notExtern notArray member value mapped

/--
**The members of a module at the owned-locals flow refine from the entry premises of the
ownership contract at the tables of the module, at every framed ghost.**

`ownedModuleCallRefinesOver` at the tables `OwnedFlow.flagsOf P costs` and `OwnedFlow.objectsOf P`,
with premises that read only the module: for a framed ghost (`framed`) and a module `P` with
distinct names (`nodup`) and distinct parameter names (`distinct`), whose declarations have
generated callees certified at `counted = true` at every entry world and entry heap (`callees`),
whose bodies pass
`ContractLine.checkCountedWith` (`lines`), `ownedFlowCheck` at the flags of the module with the
result `costs d.name` (`flowsChecked`) and `OwnedFlow.callTypesCheck` in the context of the
function section at the declaration (`callsTyped`), and at the other premises of
`ownedModuleCallRefinesOver`: the function that `functions` gives the name of a declaration of
`P` refines its body from the calls of
`OwnedFlow.CallPre (OwnedFlow.flagsOf P costs) (OwnedFlow.objectsOf P)`
(`ContractModuleCallRefinesOnPrims`). The signatures are `CountedSignature.exists_of_callees` at
the function map restricted to the names of `P`, and their tables are those of the module
(`CountedSignature.tables_eq`). No primitive call answers a name of `P`: a call of `prims` has a
name of `Source.primNames` (`notExtern`), and the function map has the name of every declaration
of `P` but no name of an operation of the `Array` or the `Nat` table (`notArray`,
`natFunctions`). It holds for every program and every framed ghost.
-/
theorem ownedModuleCallRefinesChecked {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed)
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
    (nodup : (P.map (·.name)).Nodup)
    (distinct : ∀ d ∈ P, (d.params.toList.map (·.fvarId.name)).Nodup)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (costs : Name → Nat)
    (flowsChecked :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∃ fuel, ownedFlowCheck (OwnedFlow.flagsOf P costs) fuel
          (CertiLean.Runtime.ownedArguments (d.params.toList.map (·.borrow))
            (d.params.toList.map (·.fvarId)))
          code = some (costs d.name))
    (callsTyped :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        OwnedFlow.callTypesCheck
          { input.resolved.context input.runtime with
            currentFunction := d.name
            currentParameters := d.params }
          (fun callee => (P.find? (·.name == callee)).map (·.params.toList))
          (OwnedFlow.objectsOf P) code = true)
    (natFunctions : ∀ op : Source.Model.NatCallOp, functions op.name = none)
    (arrays :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
        (R : Source.CallRel
          (CertiLean.Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls P)).withArrayCalls.withNatCalls.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ directContext caller,
          TableCallsRefineAt Source.Model.ArrayOp.table
            (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed)
            projectionIds P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
            directContext caller R)
    (nats :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
        (R : Source.CallRel
          (CertiLean.Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls P)).withArrayCalls.withNatCalls.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ directContext caller,
          NatCallsRefineAt (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
            input.program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed)
            projectionIds P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
            directContext caller R)
    (primitiveRuns :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineOn (OwnedFlow.CallPre (OwnedFlow.flagsOf P costs) (OwnedFlow.objectsOf P))
          (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P functions Source.Model.prims.call)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (notArray : ∀ op : Source.Model.ArrayOp, functions op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ContractModuleCallRefinesOnPrims Source.Model.prims.withArrayCalls.withNatCalls
      (OwnedFlow.CallPre (OwnedFlow.flagsOf P costs) (OwnedFlow.objectsOf P)) base ghostOf
      input.program projectionIds P function declaration code := by
  have restricted : ∀ d ∈ P,
      ((P.find? (·.name == d.name)).bind fun _ => functions d.name) = functions d.name :=
    fun d inP => by simp [CertiLean.Source.Readback.find?_name_of_mem nodup inP]
  refine ownedModuleCallRefinesOver framed (fun entry entryHeap => ?_) lines natFunctions arrays
    nats primitiveRuns notExtern notArray member value mapped
  have primitive : ∀ name arguments state finalState result,
      (Source.Model.prims.withPartialApply
          (GlobalInfo.ofDecls P)).withArrayCalls.withNatCalls.call
        name arguments state finalState result → ∀ d ∈ P, d.name ≠ name := by
    intro name arguments state finalState result call d inP same
    obtain ⟨callee, -, -, lookup, -⟩ := callees entry entryHeap d inP
    rcases call with (prim | ⟨op, named, -⟩) | ⟨op, named, -⟩
    · exact notExtern d inP (same ▸ Source.Model.Prim.mem_primNames prim)
    · exact Option.some_ne_none _
        (lookup.symm.trans ((congrArg functions (same.trans named.symm)).trans (notArray op)))
    · exact Option.some_ne_none _
        (lookup.symm.trans ((congrArg functions (same.trans named.symm)).trans (natFunctions op)))
  obtain ⟨signatures, -, signaturePrimitive, -, signed, -, signatureMembers, signatureMember⟩ :=
    CountedSignature.exists_of_callees (certified := input.programCertificate)
      (primitives :=
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).withArrayCalls.withNatCalls)
      (functions := fun name => (P.find? (·.name == name)).bind fun _ => functions name) costs
      (fun callee : GeneratedCallee input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed) =>
        CalleeBodyReadyWith input.programCertificate input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed) projectionIds P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true
          [] [] false drops callee.code)
      (fun d inP => by
        obtain ⟨callee, same, baseContext_eq, lookup, ready⟩ := callees entry entryHeap d inP
        exact ⟨callee, same, baseContext_eq, (restricted d inP).trans lookup, ready⟩)
      nodup
      (fun name function found => by
        cases find_eq : P.find? (·.name == name) with
        | none => simp [find_eq] at found
        | some d =>
            exact ⟨d, List.mem_of_find?_eq_some find_eq, by simpa using List.find?_some find_eq⟩)
      primitive distinct
  obtain ⟨flags_eq, objects_eq, parameters_eq⟩ :=
    CountedSignature.tables_eq nodup
      (fun d inP =>
        let ⟨signature, found, same, _⟩ := signatureMembers d inP
        ⟨signature, found, same⟩)
      (fun name signature found =>
        ⟨signatureMember name signature found, (signed name signature found).2.1⟩)
      costs (fun name signature found => (signed name signature found).1)
  refine ⟨signatures, flags_eq, objects_eq, fun d inP => ?_, signaturePrimitive,
    fun name signature found => ?_, fun name signature found => ?_⟩
  · obtain ⟨signature, found, same, -, lookup⟩ := signatureMembers d inP
    refine ⟨signature, found, same, signature.baseContext_eq, ?_, ?_⟩
    · exact (restricted d inP).symm.trans lookup
    · exact (signed d.name signature found).2.2
  · obtain ⟨cost_eq, named, -⟩ := signed name signature found
    rw [cost_eq, ← named]
    exact flowsChecked _ (signatureMember name signature found) _ signature.callee.value
  · rw [parameters_eq, signature.callee.context_eq, signature.baseContext_eq]
    exact callsTyped _ (signatureMember name signature found) _ signature.callee.value

end Input

end Closing

end CertiLean.EndToEnd
