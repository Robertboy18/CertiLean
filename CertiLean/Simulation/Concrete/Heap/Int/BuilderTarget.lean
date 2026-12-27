/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Int.BuilderPrelude

/-! # Clight execution of borrowed projections, warm reads and integer temporaries -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

variable
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {callee : GeneratedCallee program runtime}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}

    {returnType : Expr} {next : Code .impure}

variable {here after : Option (Runtime.State → Prop)}
    {module : BodyModule program functions} {declaration : LetDecl .impure}
    {base : Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds runtimeHeader base}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}

/-- A primitive outside the declaration table carries no numeric argument
precondition. The target checker supplies the call's lowering. The actual
primitive semantics gives the result type and the site transports ownership. -/
theorem BodyModule.countedPrimitiveStep
    {index : Nat} {name : Name} {args : Array (Arg .impure)}
    (shape : declaration.value = .fap name args)
    (outside : name ∉ P.map (·.name))
    (primitive : ∀ {values s t v}, primitives.call name values s t v →
      Source.Model.Prim name values s t v)
    (checked : module.checkCall profile P callee index declaration next = true)
    (keeps : TieKeeps projectionIds extra)
    (rootWarm : warm reserved rootAllocation rootMemory)
    (refined : CallsRefineOn (countedBigArguments P)
      (fun allocation state memory =>
        WithCounts 0 extra allocation state memory ∧
        RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation
          allocation state memory) program runtime projectionIds P functions primitives.call)
    (site : CountedLetStep primitives here after declaration)
    (suffix : LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) after
      program runtime primitives projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation next [] none [WithCounts 0 extra]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) here
      program runtime primitives projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.let declaration next) [] none [WithCounts 0 extra] := by
  refine BodyModule.checkCall_elim checked ?_ ?_
  · intro call _ _ resultType
    have same : call.name = name := (LetValue.fap.inj (call.value_eq.symm.trans shape)).1
    rw [CallResultType.checkModule_eq, EmitC.Utf8.Name.bytesBEq_eq, Bool.and_eq_true,
      Bool.and_eq_true, List.any_eq_true] at resultType
    obtain ⟨d, mem, hit⟩ := resultType.1.2
    exact False.elim (outside (List.mem_map.mpr ⟨d, mem, (eq_of_beq hit).trans same⟩))
  · intro call parameterTypes variables _ resultType
    have same : call.name = name := (LetValue.fap.inj (call.value_eq.symm.trans shape)).1
    subst name
    exact (LocatedRecursiveWith.callLetStepAt_of_lowering
      (good := fun allocation state memory =>
        WithCounts 0 extra allocation state memory ∧
        RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation
          allocation state memory)
      (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
        ⟨keeps.preserveCounts tied.1 relation.runtime extension preserved,
          RootFrame.WarmWithin.existing extension preserved tied.2⟩)
      (fun _ _ _ _ _ _ _ outcome _ _ tied =>
        ⟨keeps.writeCounts tied.1 outcome.finalRelation outcome.destinationLookup
          outcome.assignment, RootFrame.WarmWithin.assign outcome.destinationLookup
            outcome.assignment tied.2⟩)
      call.toCallLetTarget
      (refined.callLetRefinesAt call.toCallLetTarget
        (fun _ _ _ _ d mem named => False.elim (outside (List.mem_map.mpr ⟨d, mem, named⟩))))
      (BodyModule.checkCall_isTailCall_eq_false checked)
      (CallParameterTypes.of_checkModule parameterTypes)
      (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes variables)
      (by
        intro _ _ destination surfaceArguments _ _ argumentsEmission argumentsLength argumentsLowering fresh
        obtain rfl : surfaceArguments = call.surfaceArguments :=
          Except.ok.inj (argumentsEmission.symm.trans call.argumentsEmission)
        exact ⟨_, _, call.lowering_setup destination argumentsLength argumentsLowering fresh⟩)
      (fun _ _ _ _ called _ => CallResultType.of_prim resultType (primitive called))
      site (suffix.change_entryPremise fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
        fun _ _ _ premises extension preserved tied =>
          ⟨tied, premises, rootWarm, extension, preserved⟩

/-- A checked read of a warm once cell transports the caller invariant
without spending increments. The target table determines the slot, cell and
initializer, and the source read must agree with the stored value. -/
theorem BodyModule.countedOnceStep
    {index : Nat} {value : Name → Runtime.Value}
    (checkedProgramInput : program.input = certified.program)
    (checked : module.checkOnceRead callee.toJoinedCallee index declaration = true)
    (valueTyped : ∀ entry ∈ module.cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident},
        (name, type, slot, cell) ∈ module.cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ module.cells, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (keeps : TieKeeps projectionIds extra)
    (site : CountedLetStep primitives here after declaration)
    (suffix : LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) after
      program runtime primitives projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation next [] none [WithCounts 0 extra]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) here
      program runtime primitives projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.let declaration next) [] none [WithCounts 0 extra] := by
  obtain ⟨target, _, found, valueShape, type, notCurrent, infoRequired, callMode, referenceMode,
    parameters, slotResolution, cellResolution, initResolution, notLocal⟩ :=
    BodyModule.checkOnceReadAt_elim checked
  have member : (target.name, declaration.type, target.slot, target.cell) ∈ module.cells := by
    rw [type]
    exact List.mem_map_of_mem (f := OnceTarget.entry) (List.mem_of_getElem? found)
  have namesNodup : (program.input.definitions.map Prod.fst).Nodup := by
    rw [checkedProgramInput]
    exact certified.definitionNamesNodup
  obtain ⟨_, initSymbol⟩ := Global.ofDefinitions_findSymbol_of_name_mem
    program.input.publicNames program.input.definitions _ target.initDefined
  exact LocatedRecursiveWith.onceReadLetStep_entryPremise
    (premise := WithCounts 0 extra) (ids := target.ids)
    valueShape (valueTyped _ member)
    (by rw [type]; exact target.surfaceEmission) target.slotLowering
    (by rw [type]; exact target.readName) notCurrent infoRequired callMode referenceMode
    parameters target.onceResolution target.cellIdentifiers slotResolution cellResolution
    initResolution notLocal namesNodup target.onceMember target.separated target.stateOffset
    (filled member initSymbol) (onceReads _ member)
    (fun _ _ _ _ _ relation extension preservation tied =>
      keeps.preserveCounts tied relation.runtime extension preservation)
    (fun _ _ _ _ _ outcome tied =>
      keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup outcome.assignment)
    site suffix

/-- Read borrowed values at fresh names. When the caller later drops an
arithmetic temporary, the last binding must compute that temporary. -/
def IntBuilder.prefixCheck (P : List (Decl .impure)) (reads : List Name) (drops : List FVarId)
    (temp : Option FVarId) : List (LetDecl .impure) → Bool
  | [] => decide (temp = none)
  | d :: ds =>
    let fresh := drops.all (fun y => decide (y.name ≠ d.fvarId.name))
    match d.value with
    | .oproj .. => fresh && prefixCheck P reads drops temp ds
    | .fap f args =>
      decide (f ∉ P.map (·.name)) &&
        if f ∈ Source.Model.IntOp.names then
          decide (f ∉ reads ∧ temp.map (·.name) = some d.fvarId.name) && ds.isEmpty
        else fresh && decide (f ∉ Source.primNames) && args.isEmpty &&
          prefixCheck P reads drops temp ds
    | _ => false

/-- Check the Clight evidence for the bindings recognized by `IntBuilder.prefixCheck`.
The two tables are indexed by source name. Each lookup is validated against
the declaration, so an incorrect index cannot identify a different call. -/
def BodyModule.checkBuilderInputs
    (profile : BodyProfile program runtime projectionIds runtimeHeader base)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) (index : Name → Nat) (next : Code .impure) :
    List (LetDecl .impure) → Bool
  | [] => true
  | d :: ds =>
    (match d.value with
    | .oproj .. => profile.checkValueNode d
    | .fap f _ =>
      if f ∈ Source.Model.IntOp.names then module.checkCall profile P callee (index f) d next
      else module.checkOnceRead callee.toJoinedCallee (index f) d
    | _ => false) && BodyModule.checkBuilderInputs profile module P callee index next ds

/-- Certify borrowed projections, warm reads and an optional computed
temporary before a member call. The suffix premise matches
`BodyModule.retainedPresentApplication`. The entry invariant is the one established
by `IntBuilder.Before.ofBinding` for the same suffix locals. -/
theorem BodyModule.intBuilderPrefix
    {ds : List (LetDecl .impure)} {reads : List Name} {drops : List FVarId}
    {temp : Option FVarId} {room : Nat} {index : Name → Nat} {value : Name → Runtime.Value}
    (checkedProgramInput : program.input = certified.program)
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (calls : IntBuilder.Calls primitives P reads)
    (limit : 1 + room < 2 ^ 31)
    (source : IntBuilder.prefixCheck P reads drops temp ds = true)
    (target : module.checkBuilderInputs profile P callee index next ds = true)
    (valueTyped : ∀ entry ∈ module.cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident},
        (name, type, slot, cell) ∈ module.cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ module.cells, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (keeps : TieKeeps projectionIds extra)
    (rootWarm : warm reserved rootAllocation rootMemory)
    (refined : CallsRefineOn (countedBigArguments P)
      (fun allocation state memory =>
        WithCounts 0 extra allocation state memory ∧
        RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation
          allocation state memory) program runtime projectionIds P functions primitives.call)

    (suffix : LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some (IntBuilder.Before temp drops room)) program runtime primitives projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation next [] none
      [WithCounts 0 extra]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some (IntBuilder.Before none drops (room + temp.toList.length)))
      program runtime primitives projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (ds.foldr Code.let next) [] none [WithCounts 0 extra] := by
  induction ds with
  | nil =>
    simp [IntBuilder.prefixCheck] at source
    subst temp
    exact suffix
  | cons d ds ih =>
    simp only [IntBuilder.prefixCheck] at source
    simp only [BodyModule.checkBuilderInputs, Bool.and_eq_true] at target
    obtain ⟨step, tail⟩ := target
    split at source
    · rename_i i y shape
      simp only [shape] at step
      obtain ⟨fresh, more⟩ := Bool.and_eq_true_iff.mp source
      refine BodyModule.countedProjectionStep (profile := profile) (module := module)
        (witness := .hole) (P := P) compatibility shape ?_ keeps
        (IntBuilder.Before.projection shape
          fun z mem => of_decide_eq_true (List.all_eq_true.mp fresh z mem)) (fun _ => ih more tail)
      simp only [BodyModule.checkAtWith, BodyModule.checkBody, step, Bool.and_self]
    · rename_i f args shape
      obtain ⟨outside, rest⟩ := Bool.and_eq_true_iff.mp source
      have absent := of_decide_eq_true outside
      split at rest
      · rename_i int
        simp only [shape, ite_eq_left int] at step
        obtain ⟨op, _, rfl⟩ := List.mem_map.mp int
        cases temp with
        | none => simp at rest
        | some y =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, Option.map_some, Option.some.injEq,
            List.isEmpty_iff] at rest
          obtain ⟨⟨unread, same⟩, rfl⟩ := rest
          have eq : y = d.fvarId := by cases y; exact congrArg FVarId.mk same
          subst y
          exact BodyModule.countedPrimitiveStep shape absent
            (fun call => (calls absent call).2 unread) step keeps rootWarm refined
            (IntBuilder.Before.arith calls absent unread shape limit) suffix
      · rename_i other
        simp only [shape, ite_eq_right other] at step
        simp only [Bool.and_eq_true, decide_eq_true_eq, Array.isEmpty_iff] at rest
        obtain ⟨⟨⟨fresh, read⟩, rfl⟩, more⟩ := rest
        exact BodyModule.countedOnceStep checkedProgramInput step valueTyped filled onceReads keeps
          (IntBuilder.Before.static calls absent read shape
            fun z mem => of_decide_eq_true (List.all_eq_true.mp fresh z mem)) (ih more tail)
    · contradiction

end CertiLean.CompCert.V318.Concrete.Runtime
