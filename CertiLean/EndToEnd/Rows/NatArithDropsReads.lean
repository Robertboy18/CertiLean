/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Reads
public import CertiLean.Contract.Rows.Nat.ArithDropsModule
public import CertiLean.EndToEnd.Rows.NatArithJoinReads

/-!
# Bodies with checked drops and the Nat arithmetic after field reads, at the inline-closure header

A body whose scalar and `usize` field reads of `ScalarPrefix.readCheck` in front
(`ContractLine.readPrefixRest`) are followed by a rest on the contract route with count steps and
checked drops (`ContractLine.checkCountedWith true`) reads the scalar area of its objects first,
so its entry premise asks `ScalarHeapReady` besides the counts and the tie, and its exit gives
the counts and the tie only (`ClightCallRunBetween`).

* `EndToEnd.HeaderCountedDropsNatArithScalarCallRefines`: the claim,
  `EndToEnd.HeaderCountedDropsNatArithModuleCallRefines` with `ScalarHeapReady` in the entry
  premise of the run.
* `Closing.Input.CalleeEntryReady.countedDropsNatArithReadsCallRefines_linked` states it for a
  declaration of a module whose rest after the reads passes `ContractLine.checkCountedWith true`,
  whose `let`s after the reads are literals or calls of names outside the module
  (`bigLetValue`) and whose rests are certified at `counted = true` and `drops = true` over
  `Closing.Input.contractModuleFunctionsNat` at the headed ghost of `MpzGhost.withMalloc`: the
  body is `DropsKeeps.readsDropsCallRunNats`, and the calls, which are of names outside the
  module, refine by the primitives of `CalleeEntryReady.countedNatArithIntPrimitivesRefineAt`
  (`callsRefineEntriesOn_closeCalls` at the precondition that the callee is outside the module,
  where the bodies of the module are never entered). It holds for every program and module.
* `EndToEnd.countedReadsBody` decides the premises `lines` and `bigLets` of that theorem on one
  body at empty lists.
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

/-- `HeaderCountedDropsNatArithModuleCallRefines` from caller memories with `ScalarHeapReady`:
every terminating run of the body `code` of `declaration` over the closed calls of `P` at
`Source.Model.prims`, from a state whose arguments are big numbers at the parameters that the
body drops or passes to a call of `P` (`countedBigArguments`), is a run of `function` from the
entries of the arguments at the parameters that are not void (`nonvoidEntries`) over the Nat
arithmetic of the data runtime layers of `dispatcherBase` at the generated-main projection
identifiers, from a caller world under the counts at headroom `0` and the tie of the headed ghost
of `MpzGhost.withMalloc` of the entry world and entry heap whose memory has `ScalarHeapReady`, to
one under the counts and the tie (`ClightCallRunBetween`). -/
def HeaderCountedDropsNatArithScalarCallRefines (program : CheckedProgram)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    countedBigArguments P declaration.name arguments state →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls P)) .empty entryState code
        (.returned result bodyState) →
    ClightCallRunBetween
      (fun allocation state memory =>
        WithCounts 0 (MpzTied (MpzGhost.withMalloc entry entryHeap).headed entry) allocation
            state memory ∧
          ScalarHeapReady allocation state memory)
      (WithCounts 0 (MpzTied (MpzGhost.withMalloc entry entryHeap).headed entry)) program
      (ContractLayer.extend
        (NatArithRun.extend
          (DataRuntime dispatcherBase program
            Program.GeneratedMainInlineHeader.identifiers.projection)
          (MpzGhost.withMalloc entry entryHeap).headed)
        (MpzGhost.withMalloc entry entryHeap).headed)
      Program.GeneratedMainInlineHeader.identifiers.projection function
      (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
      state (Source.Model.leave state bodyState) result

/-- Whether the body `code` of a declaration of the module `P` reads fields in front of checked
drops: its first `let` is a scalar or `usize` field read (`ScalarPrefix.readCheck`), and the rest
after its reads (`ContractLine.readPrefixRest`) fails `ContractLine.checkCounted [] []` (a
decrement), passes `ContractLine.checkCountedWith true [] []` and has `let`s that are literals or
calls of names outside `P` (`bigLetValue`): the premises `lines` and `bigLets` of
`Closing.Input.CalleeEntryReady.countedDropsNatArithReadsCallRefines_linked` at the empty lists
`excluded` and `checked`. -/
def countedReadsBody (P : List (Decl .impure)) (code : Code .impure) : Bool :=
  let rest := ContractLine.readPrefixRest code
  (match code with
    | .let declaration _ => ScalarPrefix.readCheck declaration
    | _ => false) &&
    !ContractLine.checkCounted [] [] rest && ContractLine.checkCountedWith true [] [] rest &&
    (ContractLine.countedLets rest).all (CertiLean.Runtime.bigLetValue P ·.value)

namespace Closing.Input

variable {input : Input}

/--
**A declaration whose field reads in front are followed by checked drops and the Nat arithmetic
refines from caller memories with `ScalarHeapReady` (compiler IR → C refinement under the contract scope).**
For an input evaluated with the inline-closure header (`inline`), every selection of contracts,
list `natSelected` of kinds and selection `intSelected` of `Int.ofNat` whose slices are in
`input.program` (`sliced`, `natSliced`, `intSliced`) and every module `members` that declares no
modeled extern (`notExtern`): if at the headed ghost of `MpzGhost.withMalloc entry entryHeap` of
every entry world and entry heap every declaration of the module has a generated callee whose
rest after its field reads in front (`ContractLine.readPrefixRest`) is certified at
`counted = true` and `drops = true` over
`input.contractModuleFunctionsNat members links selection intSelected intIds natSelected`
(`callees`), every such rest passes `ContractLine.checkCountedWith true excluded checked`
(`lines`), and the `let`s of the rest of the body `code` of `declaration` are literals or calls of
names that no declaration of the module has (`bigLets`, `bigLetValue`), then the function that
the map gives the name of `declaration` refines `code` from caller memories with
`ScalarHeapReady` (`HeaderCountedDropsNatArithScalarCallRefines`). The body is
`DropsKeeps.readsDropsCallRunNats` at the tie of the headed ghost
(`MpzGhost.Framed.dropsKeeps`, `MpzGhost.Framed.keepsLetAssign`), with the field reads at the
generated-main definitions, composite environment and scalar getters of the program of the
inline-closure header; its calls are of names outside the module, so they are the primitive
calls of `CalleeEntryReady.countedNatArithIntPrimitivesRefineAt` (`callsRefineEntriesOn_closeCalls`
at that precondition, under which no body of the module is entered). It holds for every program
and module.
-/
theorem CalleeEntryReady.countedDropsNatArithReadsCallRefines_linked
    (ready : input.CalleeEntryReady) (inline : input.inlineClosure = true) {members : List Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend
                (NatArithRun.extend
                  (DataRuntime dispatcherBase input.program
                    Program.GeneratedMainInlineHeader.identifiers.projection)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
                d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend
                (NatArithRun.extend
                  (DataRuntime dispatcherBase input.program
                    Program.GeneratedMainInlineHeader.identifiers.projection)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed)
              Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctionsNat members links selection intSelected intIds
                natSelected)
              callee true [] [] false true (ContractLine.readPrefixRest callee.code))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith true excluded checked
          (ContractLine.readPrefixRest code) = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code)
    (bigLets :
      (ContractLine.countedLets (ContractLine.readPrefixRest code)).all
        (fun letDeclaration =>
          CertiLean.Runtime.bigLetValue (members.map Input.declaration) letDeclaration.value) =
          true)
    {function : Clight.Function}
    (mapped :
      input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
        declaration.name = some function) :
    HeaderCountedDropsNatArithScalarCallRefines input.program (members.map Input.declaration)
      function declaration code := by
  intro entry entryHeap arguments state entryState result bodyState typed big bound execution
  have undeclared : ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames :=
    fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember
  have free : ∀ d ∈ members.map Input.declaration, ∀ body, d.value = .code body →
      CertiLean.DelFree body := fun d found body value_eq =>
    ContractLine.delFree_of_readPrefixRest
      (ContractLine.checkCountedWith_delFree (lines d found body value_eq))
  have length : ∀ d ∈ members.map Input.declaration, ∀ function,
      input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
          d.name = some function →
        (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
          function.parameters.length := fun d found _ mapped => by
    obtain ⟨callee, rfl, _, functionLookup, _⟩ := callees entry entryHeap d found
    cases Option.some.inj (functionLookup.symm.trans mapped)
    exact callee.parameters_length
  have primitiveRuns :=
    ((ready.countedNatArithIntPrimitivesRefineAt links linked
      (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
        Program.GeneratedMainInlineHeader.identifiers.projection).isScalar
      sliced intSliced natSliced notExtern (entry := entry)
      (ghost := (MpzGhost.withMalloc entry entryHeap).headed)).on
      (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
      (pre := fun name _ _ => ∀ d ∈ members.map Input.declaration, d.name ≠ name)).entries
      (primsCall_outside undeclared)
  have entries := callsRefineEntriesOn_closeCalls primitiveRuns length
    (by
      intro _ _ _ _ d found _ _ _ _ _ _ _ _ _ _ held
      exact absurd rfl (held d found))
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, bodyReady⟩ :=
    callees entry entryHeap declaration member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  have framed := (MpzGhost.withMalloc_framed entry entryHeap).headed
  have closedArrays :
      ∀ name arguments state finalState result,
        (Source.Model.prims.closeCalls (members.map Input.declaration)).call name arguments state
            finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration))))
            (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration))).withArrayCalls.call
            Source.Model.enter Source.Model.leave name arguments state finalState result :=
    fun _ _ _ _ _ called => Source.Model.closedCall_withArrayCalls called
  have letsBig := List.all_eq_true.mp bigLets
  refine (framed.dropsKeeps Program.GeneratedMainInlineHeader.identifiers.projection
      entry).readsDropsCallRunNats (framed.keepsLetAssign entry) (fun tied => tied.2) rfl
    baseContext_eq
    (input.program_eq_headerProgram inline ▸
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
        input.programCertificate [] (input.inlineHeader_build_eq inline))
    ((congrArg CheckedProgram.composites (input.program_eq_headerProgram inline)).trans rfl)
    (input.program_eq_headerProgram inline ▸
      GetterMembers.ofProgram input.programCertificate [] (input.inlineHeader_build_eq inline))
    callee.functionNames
    (programNatLiteralTargetCompatibilityAtDeclaration input.programCertificate
      (by rw [callee.context_eq, baseContext_eq]) rfl)
    rfl bodyReady (lines _ member _ callee.value)
    (Source.Model.prims_keepsBig.withPartialApply _) free
    (fun _ _ _ _ _ called =>
      Source.closedCall_of_le (fun _ _ _ _ _ prim => Or.inl prim)
        (closedArrays _ _ _ _ _ called))
    (TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id) fun _ _ _ _ _ called => called)
    (TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
      Source.Model.NatCallOp.call_of_withArrayCalls closedArrays)
    (fun _ _ _ _ _ _ _ outside called =>
      Source.prim_of_closedCall_outside outside (closedArrays _ _ _ _ _ called))
    (ids := countedCallIds (members.map Input.declaration) callee.code)
    (fun letDeclaration found =>
      CertiLean.Runtime.BigLet.of_bigCalls rfl (fun _ _ _ _ _ called => called)
        (letsBig letDeclaration found) (by
          intro _ _ _ _ _ _ _ step bounded _ heap
          exact Source.Model.Prim.bigAt step bounded heap))
    (CallsRefineOn.ofEntries length entries) entries
    (fun letDeclaration found name _ value_eq _ _ _ _ _ d inModule same => by
      have outside := letsBig letDeclaration found
      rw [value_eq] at outside
      simp only [CertiLean.Runtime.bigLetValue, Bool.not_eq_true', List.any_eq_false,
        beq_iff_eq] at outside
      exact outside d inModule same)
    typed
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration))))
      (Source.Model.prims.closeCalls (members.map Input.declaration)).call _ _ _).symm.trans bound)
    ?_ execution
  rw [countedDecIds_readPrefixRest]
  exact big _ member rfl _ callee.value

/-- The `let` premise of `countedDropsNatArithReadsCallRefines_linked` holds of a body that
returns at once, in every module. -/
example (P : List (Decl .impure)) (x : FVarId) :
    (ContractLine.countedLets (ContractLine.readPrefixRest (.return x : Code .impure))).all
        (fun letDeclaration => CertiLean.Runtime.bigLetValue P letDeclaration.value) =
      true := rfl

end Closing.Input

end CertiLean.EndToEnd
