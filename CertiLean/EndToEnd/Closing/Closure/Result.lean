/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Wrapper
public import CertiLean.Simulation.Concrete.Closure.Continuation

/-! # Wrappers that branch on the result of a closure call

`NoFurtherCalls.project`, `.inc`, `.dec` and `.branch` extend `NoFurtherCalls` over projections,
reference count instructions and case splits. `CaseWrapperRefines` is the wrapper claim whose
source premises include the condition `ClosureReturnReady frame budget` on the results of the
forwarded call. `Closing.Input.LineCalleeReady.caseWrapper` proves it for a wrapper body that binds
one scalar constructor of object type with zero `size`, `usize` and `ssize` and index below
`2 ^ 31`, then the call of the member, and then a suffix with `NoFurtherCalls` whose cases satisfy
`ClosureCasesReadyOn`. Its premises are the member's `ModuleEntryClosureSpinesRefinesTo` claim,
the line checks of both functions, a checked program whose input is the program of `input`'s
certificate, a `functions` map that holds the member, the call checks `checkCall` and
`ordinaryCall` of the call, `CountedApplicationsRefine` for an `applyClosure` whose results are
objects, a box header certificate of `input`'s header (`HeaderBoundaryCertificate`), a result
name fresh for `frame`, a common base context of the two callees, and a code map `code` that sends
each partially applied function of the member to the pointer of its symbol at offset zero.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

open Source.Ownership.Invariant

/-- A projection reads an existing field and makes no direct call. -/
theorem NoFurtherCalls.project (d : LetDecl .impure) (i : Nat) (x : FVarId)
    (shape : d.value = .oproj i x) {k : Code .impure} (tail : NoFurtherCalls k) :
    NoFurtherCalls (.let d k) := by
  unfold NoFurtherCalls
  rw [LetsHold]
  exact ⟨(fun _ _ eq => nomatch shape.symm.trans eq), tail⟩

/-- The reference-count increment adds no direct call. -/
theorem NoFurtherCalls.inc (x : FVarId) (n : Nat) (c p : Bool) {k : Code .impure}
    (tail : NoFurtherCalls k) : NoFurtherCalls (.inc x n c p k) := by
  simpa only [NoFurtherCalls, LetsHold] using tail

/-- The release adds no direct call. -/
theorem NoFurtherCalls.dec (x : FVarId) (n : Nat) (c p : Bool) (o : Option Nat)
    {k : Code .impure} (tail : NoFurtherCalls k) : NoFurtherCalls (.dec x n c p o k) := by
  simpa only [NoFurtherCalls, LetsHold] using tail

/-- The call restriction holds on every possible branch. -/
theorem NoFurtherCalls.branch (cs : Cases .impure)
    (arms : ∀ a ∈ cs.alts.toList, NoFurtherCalls a.getCode) :
    NoFurtherCalls (.cases cs) :=
  LetsHold.ofCases arms

/-- A wrapper may use the returned constructor under a source condition on the
actual forwarded call. The root and retained frame share one ownership budget.
No assumption mentions the emitted continuation, a target execution or the counts. -/
def CaseWrapperRefines (init : ForwardScalars) (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (globals : GlobalInfo)
    (frame : List FVarId)
    (input member : Closing.Input) (args : Array (Arg .impure)) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (spines : List (FVarId × List Nat))
    (room : Nat) (closures : Bool)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  let prim := (Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals
    [member.declaration]
  ∀ arguments state entryState result bodyState forwarded,
    ParametersTyped input.declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model prim) input.declaration.params.toList arguments
      (Source.Model.enter state) = some entryState →
    Source.Readback.evalArgs? (CertiLean.Runtime.model prim) (init.frame entryState) args.toList =
      some forwarded →
    ClosureEntryPre member.declaration.params.toList keep tagged shared spines room closures
      forwarded state →
    (∀ t v, prim.call member.declaration.name forwarded (init.frame entryState) t v →
      ClosureReturnReady frame t v) →
    Exec (CertiLean.Runtime.model prim) .empty entryState input.code (.returned result bodyState) →
    ClightCallRunAt (WithCounts 0 fun allocation source memory =>
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
      program runtime ids input.function (GeneratedValueType · input.declaration.type)
      (nonvoidEntries input.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- The continuation is checked separately from the loop's field paths. -/
def CasePathWrapper (wide : Bool) (init : ForwardScalars) (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (globals : GlobalInfo)
    (frame : List FVarId)
    (input member : Closing.Input) (args : Array (Arg .impure)) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (spines : List (FVarId × List Nat))
    (room : Nat) (closures : Bool)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  let prim := (Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals
    [member.declaration]
  ∀ arguments state entryState result bodyState forwarded,
    ParametersTyped input.declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model prim) input.declaration.params.toList arguments
      (Source.Model.enter state) = some entryState →
    Source.Readback.evalArgs? (CertiLean.Runtime.model prim) (init.frame entryState) args.toList =
      some forwarded →
    PathPre wide member.declaration.params.toList keep tagged shared spines room closures
      forwarded state →
    (∀ t v, prim.call member.declaration.name forwarded (init.frame entryState) t v →
      ClosureReturnReady frame t v) →
    Exec (CertiLean.Runtime.model prim) .empty entryState input.code (.returned result bodyState) →
    ClightCallRunAt (WithCounts 0 fun allocation source memory =>
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
      program runtime ids input.function (GeneratedValueType · input.declaration.type)
      (nonvoidEntries input.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- Forward to a checked loop and branch on the returned accumulator. -/
theorem Closing.Input.LineCalleeReady.casePaths {wide : Bool}
    (input member : Closing.Input)
    (ready : input.LineCalleeReady) (memberReady : member.LineCalleeReady)
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo} {code : Name → Value}
    {keep tagged shared : Param .impure → Bool} {spines : List (FVarId × List Nat)}
    {room : Nat} {closures : Bool}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (claim : ModulePathRuns wide program runtime ids globals [member.declaration]
      member.function member.declaration member.code code keep tagged shared spines room closures
      applyClosure)
    (checked : program.input = input.programCertificate.program)
    {functions : Name → Option Clight.Function}
    (lookup : functions member.declaration.name = some member.function)
    (applications : CountedApplicationsRefine runtime ids code applyClosure 0)
    (objects : ∀ {c vs s t v}, applyClosure c vs s t v → v.IsObject)
    (box : Nonempty (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context input.header))
    {profile : BodyProfile program runtime ids input.header
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)}
    {table : BodyModule program functions}
    {d : LetDecl .impure} {info : CtorInfo} {fields : Array (Arg .impure)}
    (value : d.value = .ctor info fields) (scalar : info.isScalar = true)
    (size : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0)
    (fit : info.cidx < 2 ^ 31) (obj : Direct.isObjectType d.type = true)
    {decl : LetDecl .impure} {args : Array (Arg .impure)} {k : Code .impure}
    {frame : List FVarId}
    (free : NoFurtherCalls k)
    (shape : input.code = .let d (.let decl k))
    (target : decl.value = .fap member.declaration.name args)
    (called : table.checkCall profile [member.declaration] (ready.callee program runtime) 0 decl k = true)
    (ordinary : ordinaryCall (ready.callee program runtime).directContext decl.value = true)
    (fresh : ∀ y ∈ frame, y.name ≠ decl.fvarId.name)
    (suffix : ClosureCasesReadyOn input.programCertificate program runtime ids [member.declaration]
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
      functions (ready.callee program runtime) [] false [] false [(decl.fvarId, [])]
      (fun _ => none) (decl.fvarId :: frame) [] [] [] k
      (fun c a s m => EmbeddedClosureHeapRelation a.embedding c s.heap m))
    (sameBase : (memberReady.callee program runtime).baseContext =
      (ready.callee program runtime).baseContext)
    (pointers : ∀ {f : Name} {info : Direct.FunctionInfo}
      (source : PartialApplicationSourceFunction member.directContext LP64ClightContext.context f info)
      block, (clightModel program runtime).findSymbol source.identifier = some block →
        code f = .pointer block Offset.zero) :
    CasePathWrapper wide (.step d info fields value scalar .done) program runtime ids globals
      frame input member args code keep tagged shared spines room closures applyClosure := by
  intro arguments state entryState result bodyState forwarded typed bound order pre post execution
  let init := ForwardScalars.step d info fields value scalar .done
  let top := ready.callee program runtime
  let P := [member.declaration]
  let prim := (Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals
  let R := PathCalls wide globals P member.declaration keep tagged shared spines room closures applyClosure
  have refined := claim.callsRefineAt (List.mem_singleton_self _) (by simp) memberReady.value
    memberReady.notExtern lookup memberReady.parameters_length
  have full : input.code = init.wrap (.let decl k) := shape
  rw [full] at execution
  have restricted := init.restrictPaths free target (by
    intro values evaluated
    cases Option.some.inj ((Source.Readback.evalArgs?_of_evalArgs evaluated).symm.trans order)
    obtain ⟨owned, fits, tags, sharing, shapes⟩ := pre
    have frame : entryState.heap = state.heap ∧ entryState.next = state.next :=
      CertiLean.Runtime.State.heap_next_of_bindParams (state := Source.Model.enter state) bound
    have heap := (init.heap_next entryState).1.trans frame.1
    have cursor := (init.heap_next entryState).2.trans frame.2
    exact ⟨owned.of_heap_eq heap cursor,
      fun a o h => fits a o (heap ▸ h),
      fun v h => (tags v h).of_heap_eq heap, sharing.of_heap_eq heap,
      fun p v h i hi => (shapes p v h i hi).of_heap_eq heap⟩) execution
  rw [← full] at restricted
  have binding := (Source.bindParams_withCall (rt := CertiLean.Runtime.model prim) R _ _ _).trans
    ((Source.bindParams_withCall (rt := CertiLean.Runtime.model prim)
      ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P).call _ _ _).symm.trans
      bound)
  refine CountedClightCallRunAbove.clightCallRunAt
    (CountedClightCallRunAboveTo.of_closureCountedRecursiveAt top (fun _ _ _ => True)
      (primitives := { prim with call := R }) (fact := fun s => s = entryState)
      ?_ binding (SourceStateTyped.of_bindParams top.parameterTypes typed
        (SourceStateTyped.enter top.directContext state) bound) rfl restricted)
  intro locals allocated root reserved memory
  have returns := top.returnTypesReady
  have eq : top.code = .let d (.let decl k) := shape
  rw [eq] at returns ⊢
  refine GeneratedCallee.scalarBeforeCall (callee := top) (certified := input.programCertificate)
    checked rfl (Classical.choice box) (fun _ _ _ _ ev => ev) value scalar size fit obj ?_
  refine BodyModule.closureContinuation (prim := prim) (R := R)
    checked rfl (fun _ _ _ _ _ h => h.1) applications objects refined.1 refined.2
    (fun {_ _} source block found =>
      pointers (source.transport (GeneratedCallee.requireFunction_directContext_eq
        (target := memberReady.callee program runtime) (callee := top) sameBase _)) block found)
    called ordinary fresh suffix returns.letDecl_next.letDecl_next allocated ?_
  intro t v ev
  rw [target] at ev
  obtain ⟨vs, eval, call⟩ := Source.evalLet_fap_inv ev
  have read : Source.Readback.evalArgs? (CertiLean.Runtime.model
      ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      (init.frame entryState) args.toList = some vs :=
    Source.Readback.evalArgs?_of_evalArgs (Source.evalArgs_withCall
      (rt := CertiLean.Runtime.model { prim with call := R })
      (c := ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P).call) eval)
  cases Option.some.inj (read.symm.trans order)
  exact post t v call.1

/-- Check a scalar initializer, the direct call into a certified loop, and
each branch that consumes its result. The initializer determines the precise
source frame at which the loop's return condition is needed. -/
theorem Closing.Input.LineCalleeReady.caseWrapper
    (input member : Closing.Input)
    (ready : input.LineCalleeReady) (memberReady : member.LineCalleeReady)
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo} {code : Name → Value}
    {keep tagged shared : Param .impure → Bool} {spines : List (FVarId × List Nat)}
    {room : Nat} {closures : Bool}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (claim : ModuleEntryClosureSpinesRefinesTo program runtime ids globals [member.declaration]
      member.function member.declaration member.code code keep tagged shared spines room closures
      applyClosure)
    (checked : program.input = input.programCertificate.program)
    {functions : Name → Option Clight.Function}
    (lookup : functions member.declaration.name = some member.function)
    (applications : CountedApplicationsRefine runtime ids code applyClosure 0)
    (objects : ∀ {c vs s t v}, applyClosure c vs s t v → v.IsObject)
    (box : Nonempty (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context input.header))
    {profile : BodyProfile program runtime ids input.header
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)}
    {table : BodyModule program functions}
    {d : LetDecl .impure} {info : CtorInfo} {fields : Array (Arg .impure)}
    (value : d.value = .ctor info fields) (scalar : info.isScalar = true)
    (size : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0)
    (fit : info.cidx < 2 ^ 31) (obj : Direct.isObjectType d.type = true)
    {decl : LetDecl .impure} {args : Array (Arg .impure)} {k : Code .impure}
    {frame : List FVarId}
    (free : NoFurtherCalls k)
    (shape : input.code = .let d (.let decl k))
    (target : decl.value = .fap member.declaration.name args)
    (called : table.checkCall profile [member.declaration] (ready.callee program runtime) 0 decl k = true)
    (ordinary : ordinaryCall (ready.callee program runtime).directContext decl.value = true)
    (fresh : ∀ y ∈ frame, y.name ≠ decl.fvarId.name)
    (suffix : ClosureCasesReadyOn input.programCertificate program runtime ids [member.declaration]
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
      functions (ready.callee program runtime) [] false [] false [(decl.fvarId, [])]
      (fun _ => none) (decl.fvarId :: frame) [] [] [] k
      (fun c a s m => EmbeddedClosureHeapRelation a.embedding c s.heap m))
    (sameBase : (memberReady.callee program runtime).baseContext =
      (ready.callee program runtime).baseContext)
    (pointers : ∀ {f : Name} {info : Direct.FunctionInfo}
      (source : PartialApplicationSourceFunction member.directContext LP64ClightContext.context f info)
      block, (clightModel program runtime).findSymbol source.identifier = some block →
        code f = .pointer block Offset.zero) :
    CaseWrapperRefines (.step d info fields value scalar .done) program runtime ids globals
      frame input member args code keep tagged shared spines room closures applyClosure :=
  Closing.Input.LineCalleeReady.casePaths (wide := false) input member ready memberReady claim checked lookup
    applications objects box (profile := profile) (table := table) value scalar size fit obj
    free shape target called ordinary fresh suffix sameBase pointers

end CertiLean.EndToEnd
